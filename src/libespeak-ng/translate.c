/*
 * Copyright (C) 2005 to 2014 by Jonathan Duddington
 * email: jonsd@users.sourceforge.net
 * Copyright (C) 2015-2017 Reece H. Dunn
 *
 * This program is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 3 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with this program; if not, see: <http://www.gnu.org/licenses/>.
 */

#include "config.h"

#include <ctype.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <wctype.h>

#include <espeak-ng/espeak_ng.h>
#include <espeak-ng/speak_lib.h>
#include <espeak-ng/encoding.h>

#include "translate.h"
#include "common.h"
#include "dictionary.h"           // for TranslateRules, LookupDictList, Cha...
#include "phoneme.h"              // for phonSWITCH, PHONEME_TAB, phonPAUSE_...
#include "phonemelist.h"          // for MakePhonemeList
#include "readclause.h"           // for towlower2, Eof, ReadClause, is_str_...
#include "synthdata.h"            // for SelectPhonemeTable, LookupPhonemeTable
#include "synthesize.h"           // for PHONEME_LIST2, N_PHONEME_LIST, PHON...
#include "ucd/ucd.h"              // for ucd_toupper
#include "voice.h"                // for voice, voice_t
#include "speech.h"               // for MAKE_MEM_UNDEFINED
#include "translateword.h"

static int CalcWordLength(int source_index, int charix_top, short int *charix, WORD_TAB *words, int word_count);
static void CombineFlag(Translator *tr, WORD_TAB *wtab, int wtab_remaining, char *word, int *flags, unsigned char *p, char *word_phonemes);
static void SwitchLanguage(const char *word, char *out);
static void ReplaceSwitchNameWithTableNumber(char *phonemes);
static int TranslateWordWithBounds(Translator *tr, char *word_start, WORD_TAB *wtab, int wtab_remaining, char *word_out, int depth);

Translator *translator = NULL; // the main translator
Translator *translator2 = NULL; // secondary translator for certain words
static char translator2_language[20] = { 0 };
Translator *translator3 = NULL; // tertiary translator for certain words
static char translator3_language[20] = { 0 };
Translator *translator4 = NULL; // for a word of a $text replacement that switches language
static char translator4_language[20] = { 0 };

FILE *f_trans = NULL; // phoneme output text
int option_tone_flags = 0; // bit 8=emphasize allcaps, bit 9=emphasize penultimate stress
int option_phonemes = 0;
int option_phoneme_events = 0;
int option_endpause = 0; // suppress pause after end of text
int option_capitals = 0;
int option_punctuation = 0;
int option_sayas = 0;
static int option_sayas2 = 0; // used in translate_clause()
static int option_emphasis = 0; // 0=normal, 1=normal, 2=weak, 3=moderate, 4=strong
int option_ssml = 0;
int option_phoneme_input = 0; // allow [[phonemes]] in input
int option_wordgap = 0;

static int count_sayas_digits;
int skip_sentences;
int skip_words;
int skip_characters;
char skip_marker[N_MARKER_LENGTH];
bool skipping_text; // waiting until word count, sentence count, or named marker is reached
int end_character_position;
int count_sentences;
static int count_words;
int clause_start_char;
int clause_start_word;
static bool new_sentence;
static int word_emphasis = 0; // set if emphasis level 3 or 4
static int embedded_flag = 0; // there are embedded commands to be applied to the next phoneme, used in TranslateWord2()
static bool phoneme_input_switched = false;

static int max_clause_pause = 0;
static bool any_stressed_words;
int pre_pause;
static ALPHABET *current_alphabet;

char word_phonemes[N_WORD_PHONEMES]; // a word translated into phoneme codes
// first stage of text->phonemes, holds a whole clause
#define N_PH_LIST2 (N_TR_SOURCE * 30)
static int n_ph_list2;
static PHONEME_LIST2 ph_list2[N_PH_LIST2];

// copy of a range of ph_list2, built by LoadPiece()
int n_ph_piece;
PHONEME_LIST2 ph_piece[N_PHONEME_LIST];
// MakePhonemeList() inserts phonemes, so the pieces of a split clause leave room for them
#define N_PIECE_LIMIT (N_PHONEME_LIST - 200)

typedef struct {
	char voice_change_name[40];
	int next; // first entry of ph_list2 which is not in a piece yet
	int reported_terminator;
	int terminator;
	int tone;
	int pause;
	int embedded_count;
	unsigned int source_index;
	bool starts_sentence;
	bool continued; // the current piece is not the first
	int word_events; // start-of-word count of the previous piece, continues word numbering
	int next_embedded_start;
} CLAUSE;

static CLAUSE clause;

wchar_t option_punctlist[N_PUNCTLIST] = { 0 };

// these are overridden by defaults set in the "speak" file
int option_linelength = 0;

#define N_EMBEDDED_LIST  250
static int embedded_ix;
static int embedded_read;
unsigned int embedded_list[N_EMBEDDED_LIST];
int embedded_start; // where the current piece starts reading embedded_list

// the source text of a single clause (UTF8 bytes)
static char source[N_TR_SOURCE+40]; // extra space for embedded command & voice change info at end

int n_replace_phonemes;
REPLACE_PHONEMES replace_phonemes[N_REPLACE_PHONEMES];

// other characters which break a word, but don't produce a pause
static const unsigned short breaks[] = { '_', 0 };

void DeleteTranslator(Translator *tr)
{
	if (!tr) return;

	if (tr->data_dictlist != NULL)
		free(tr->data_dictlist);
	free(tr);
}

int lookupwchar(const unsigned short *list, int c)
{
	// Is the character c in the list ?
	int ix;

	for (ix = 0; list[ix] != 0; ix++) {
		if (list[ix] == c)
			return ix+1;
	}
	return 0;
}

char *strchr_w(const char *s, int c)
{
	// return NULL for any non-ascii character
	if (c >= 0x80)
		return NULL;
	return strchr((char *)s, c); // (char *) is needed for Borland compiler
}

static bool ShouldSplitIdeographs(Translator *tr, int c, int prev)
{
	if (tr->langopts.ideographs && ((c > 0x3040) || (prev > 0x3040)))
		return true;

	// A non-ideographic base language may nominate an ideographic alternate
	// translator (Arabic uses Mandarin for Han characters). Split that run in
	// the same way as the alternate translator would, so every Han character
	// reaches its dictionary entry instead of one long foreign-script token.
	if (tr->langopts.alt_alphabet != 0) {
		const ALPHABET *alpha_c = AlphabetFromChar(c);
		const ALPHABET *alpha_prev = AlphabetFromChar(prev);
		if (((alpha_c != NULL) && (alpha_c->offset == tr->langopts.alt_alphabet)
				&& (alpha_c->flags & AL_IDEOGRAPHS))
				|| ((alpha_prev != NULL) && (alpha_prev->offset == tr->langopts.alt_alphabet)
				&& (alpha_prev->flags & AL_IDEOGRAPHS)))
			return true;
	}
	return false;
}

static void SegmentReplacement(Translator *tr, const char *text, char *out, int out_size)
{
	// Apply the word-splitting rules of the clause tokenizer (TranslateClause)
	// to dictionary replacement text, so that a $textmode replacement is
	// re-translated in the same word units as if it had been normal input:
	// for languages with langopts.ideographs each CJK character is a separate
	// word (so that hanzi words can match their multi-word *_list entries),
	// and a non-alpha mark such as a Thai tone mark terminates a word instead
	// of derailing the letter-to-phoneme rules mid-word.  A hyphen between two
	// letters also ends a word, as it does in normal input; without this a
	// hyphenated replacement name ("Burkina-Faso", "États-Unis") is handed to
	// the rules as one token, which stops at the hyphen and drops the rest.
	// Other ASCII characters are kept in-word, so that Latin-script
	// replacement text such as "cai3hong2" stays a single word.
	int ix = 0, out_ix = 0;
	int c = 0;

	while (text[ix] != 0) {
		int prev = c;
		int nbytes = utf8_in(&c, &text[ix]);
		bool insert_space = false;

		if (IsAlpha(prev)) {
			if (IsAlpha(c)) {
				if (ShouldSplitIdeographs(tr, c, prev))
					insert_space = true; // each ideograph is a separate word
			} else if (c == '-') {
				int next;

				utf8_in(&next, &text[ix + nbytes]);
				if (IsAlpha(next)) {
					// hyphen between two letters: the clause tokenizer turns it
					// into a word break, so do the same and drop the hyphen
					if (out_ix + 2 > out_size)
						break;
					out[out_ix++] = ' ';
					ix += nbytes;
					c = ' ';
					continue;
				}
			} else if (!IsSpace(c) && (c >= 0x80) && (wcschr(tr->punct_within_word, c) == 0))
				insert_space = true; // eg. a Thai tone mark ends the word, as in the clause tokenizer
		} else if ((prev >= 0x80) && !IsSpace(prev) && IsAlpha(c) && (wcschr(tr->punct_within_word, prev) == 0))
			insert_space = true; // a letter after such a mark starts a new word

		if (out_ix + nbytes + 2 > out_size)
			break;
		if (insert_space)
			out[out_ix++] = ' ';
		memcpy(&out[out_ix], &text[ix], nbytes);
		out_ix += nbytes;
		ix += nbytes;
	}
	out[out_ix] = 0;
}

static void SpellWordInTranslator4(const char *word, WORD_TAB *wtab, int wtab_remaining, char *ph_buf, size_t size)
{
	// as TranslateClause() does for FLAG_SPELLWORD; a letter whose phonemes start with phonSWITCH is skipped
	ph_buf[0] = 0;
	for (const char *pw = word; (*pw != ' ') && (*pw != 0);) {
		char letter[16] = { 0 };
		char letter_phonemes[N_WORD_PHONEMES];
		int c;
		int nbytes = utf8_in(&c, pw);
		memset(&letter[1], ' ', 9);
		memcpy(&letter[3], pw, nbytes);
		letter_phonemes[0] = 0;
		// TranslateLetter() selects the voice's table after a letter in another language
		SelectPhonemeTable(translator4->phoneme_tab_ix);
		TranslateWord3(translator4, &letter[3], wtab, wtab_remaining, NULL, &any_stressed_words, current_alphabet, letter_phonemes, sizeof(letter_phonemes));
		size_t len = strlen(ph_buf);
		if ((letter_phonemes[0] != 0) && (letter_phonemes[0] != phonSWITCH) && (len + strlen(letter_phonemes) + 1 < size)) {
			// each letter is a word, as in TranslateClause()
			if (len > 0)
				ph_buf[len++] = phonEND_WORD;
			strcpy(&ph_buf[len], letter_phonemes);
		}
		pw += nbytes;
	}
}

static void TranslateWordInOtherLanguage(const Translator *tr, char *word, WORD_TAB *wtab, int wtab_remaining, int depth)
{
	// word_phonemes holds phonSWITCH and a language name (empty for the default voice).
	// Replace it with the word's phonemes in that language, enclosed by phoneme table switches.
	// translator4 is used because TranslateLetter() replaces translator3, and tr may be translator2.
	char ph_buf[N_WORD_PHONEMES];
	int new_phoneme_tab = -1;
	bool spell = false;

	// As in TranslateWord2(), a second language switch is followed once.
	int attempts = 0;
	while ((attempts < 2) && !spell && (word_phonemes[0] == phonSWITCH)) {
		attempts++;
		strcpy(ph_buf, word_phonemes);
		new_phoneme_tab = SetTranslator4((ph_buf[1] == 0) ? ESPEAKNG_DEFAULT_VOICE : &ph_buf[1]);
		word_phonemes[0] = 0;
		if (new_phoneme_tab < 0)
			break;
		// through TranslateWordWithBounds(), so that a $text entry of that language is expanded
		char replaced[N_WORD_BYTES+1] = { 0 };
		spell = (TranslateWordWithBounds(translator4, word, wtab, wtab_remaining, replaced, depth+1) & FLAG_SPELLWORD) != 0;
	}

	if (new_phoneme_tab < 0) {
		SelectPhonemeTable(tr->phoneme_tab_ix);
		// as TranslateWord2() does when the language does not load: say something
		snprintf(word_phonemes, sizeof(word_phonemes), "%c%c", phonSCHWA, phonSCHWA);
		return;
	}

	if (spell || (word_phonemes[0] == phonSWITCH)) {
		// The switches loop, or the language asks to spell the word: spell it, as TranslateWord2() does.
		SpellWordInTranslator4(word, wtab, wtab_remaining, ph_buf, sizeof(ph_buf));
	} else
		strcpy(ph_buf, word_phonemes);
	SelectPhonemeTable(tr->phoneme_tab_ix);

	// The switches add 4 bytes; a word that does not fit is dropped,
	// because a cut phonSWITCH makes later readers run past the string.
	if ((ph_buf[0] == 0) || (strlen(ph_buf) + 4 >= sizeof(word_phonemes)))
		word_phonemes[0] = 0;
	else
		snprintf(word_phonemes, sizeof(word_phonemes), "%c%c%s%c%c", phonSWITCH, new_phoneme_tab, ph_buf, phonSWITCH, tr->phoneme_tab_ix);
}

// Replaces the language switch in word_phonemes. Inside translator4 the word is spelled instead.
static void TranslateSwitchedWord(const Translator *tr, char *word, WORD_TAB *wtab, int wtab_remaining, int depth)
{
	if (tr != translator4) {
		TranslateWordInOtherLanguage(tr, word, wtab, wtab_remaining, depth);
		return;
	}
	// a switch to another language inside translator4 would delete it while in use, so spell the word
	char ph_buf[N_WORD_PHONEMES];
	SpellWordInTranslator4(word, wtab, wtab_remaining, ph_buf, sizeof(ph_buf));
	strcpy(word_phonemes, ph_buf);
}

static int TranslateWordWithBounds(Translator *tr, char *word_start, WORD_TAB *wtab, int wtab_remaining, char *word_out, int depth)
{
	char words_phonemes[N_WORD_PHONEMES]; // a word translated into phoneme codes
	char *phonemes = words_phonemes;


	int flags = TranslateWord3(tr, word_start, wtab, wtab_remaining, word_out, &any_stressed_words, current_alphabet, word_phonemes, sizeof(word_phonemes));
	if (flags & FLAG_TEXTMODE && word_out) {
		// Ensure that start of word rules match with the replaced text,
		// so that emoji and other characters are pronounced correctly.
		// The buffer allows for a space inserted after every character of
		// the replacement by SegmentReplacement().
		char word[2+N_WORD_BYTES*2];
		word[0] = 0;
		word[1] = ' ';
		SegmentReplacement(tr, word_out, word+2, sizeof(word)-2);
		word_out = word+2;

			bool first_word = true;
			int available = N_WORD_PHONEMES;
		while (*word_out && available > 1) {
			int c;
			int nbytes = utf8_in(&c, word_out);
			if (iswupper(c)) {
				char lower_buf[8];
				int n_lower;

				wtab->flags |= FLAG_FIRST_UPPER;
				// towlower2(), not tolower(): the latter only knows ASCII, and
				// on a non-ASCII capital (Казахстан, Καζακστάν) it returned a
				// value whose UTF-8 form is a different length, which corrupted
				// the first letter of the word. Leave the letter alone if its
				// lower case form does not fit the same number of bytes.
				n_lower = utf8_out(towlower2(c, tr), lower_buf);
				if (n_lower == nbytes)
					memcpy(word_out, lower_buf, nbytes);
			} else {
				wtab->flags &= ~FLAG_FIRST_UPPER;
			}

			// dictionary_skipwords is a global variable and TranslateWord3 will reset it to 0 at the beginning.
			// However, dictionary_skipwords value is still needed outside this scope.
			// So we backup and restore it at the end of this scope.
			int skipwords = dictionary_skipwords;
			int word_flags;
			if (depth < 3) {
				// translate through TranslateWordWithBounds so that a replacement
				// word which itself has a $textmode entry is expanded too: eg. an
				// emoji entry replaces the emoji by hanzi, and the hanzi words map
				// to pinyin through *_list. The depth limit guards against an
				// entry cycle in the dictionary (a $textmode b, b $textmode a).
				char word_replacement2[N_WORD_BYTES+1];
				word_replacement2[0] = 0;
				word_flags = TranslateWordWithBounds(tr, word_out, wtab, wtab_remaining, word_replacement2, depth+1);
			} else
				word_flags = TranslateWord3(tr, word_out, wtab, wtab_remaining, NULL, &any_stressed_words, current_alphabet, word_phonemes, sizeof(word_phonemes));

			if ((word_phonemes[0] == phonSWITCH) && !(word_flags & FLAG_TEXTMODE))
				TranslateSwitchedWord(tr, word_out, wtab, wtab_remaining, depth);

			// drop a word that, with its phonEND_WORD, does not fit in the space left:
			// a cut phonSWITCH makes later readers run past the string
			if ((int)strlen(word_phonemes) + 1 >= available)
				word_phonemes[0] = 0;

			int n;
			if (first_word) {
				n = snprintf(phonemes, available, "%s", word_phonemes);
				first_word = false;
			} else {
				n = snprintf(phonemes, available, "%c%s", phonEND_WORD, word_phonemes);
			}

			available -= n;
			phonemes += n;

			// skip to the next word in a multi-word replacement. Always skip at least one word.
			for (dictionary_skipwords++; dictionary_skipwords > 0; dictionary_skipwords--) {
				while (*word_out && !isspace2((unsigned char)*word_out)) ++word_out;
				while (isspace2((unsigned char)*word_out))  ++word_out;
			}
			dictionary_skipwords = skipwords;
		}

		// If the list file contains a text replacement to another
		// entry in the list file, e.g.:
		//     ripost     riposte $text
		//     riposte    rI#p0st
		// calling it from a prefix or suffix rule such as 'riposted'
		// causes word_out[0] to be NULL, as TranslateWord3 has the
		// information needed to perform the mapping. In this case,
		// no phonemes have been written in this loop and the phonemes
		// have been calculated, so don't override them.
		if (phonemes != words_phonemes) {
			snprintf(word_phonemes, sizeof(word_phonemes), "%s", words_phonemes);
		}
	}
	return flags;
}

int TranslateWord(Translator *tr, char *word_start, WORD_TAB *wtab, char *word_out)
{
	return TranslateWordWithBounds(tr, word_start, wtab, 0, word_out, 0);
}

static void SetPlist2(PHONEME_LIST2 *p, unsigned char phcode)
{
	p->phcode = phcode;
	p->stresslevel = 0;
	p->tone_ph = 0;
	p->synthflags = embedded_flag;
	p->sourceix = 0;
	embedded_flag = 0;
}

static int CountSyllables(unsigned char *phonemes)
{
	int count = 0;
	int phon;
	while ((phon = *phonemes++) != 0) {
		if (phoneme_tab[phon]->type == phVOWEL)
			count++;
	}
	return count;
}

static void Word_EmbeddedCmd(void)
{
	// Process embedded commands for emphasis, sayas, and break
	int embedded_cmd;
	do {
		embedded_cmd = embedded_list[embedded_read++];
		int value = embedded_cmd >> 8;

		switch (embedded_cmd & 0x1f)
		{
		case EMBED_Y:
			option_sayas = value;
			break;

		case EMBED_F:
			option_emphasis = value;
			break;

		case EMBED_B:
			// break command
			if (value == 0)
				pre_pause = 0; // break=none
			else
				pre_pause += value;
			break;
		}
	} while (((embedded_cmd & 0x80) == 0) && (embedded_read < embedded_ix));
}

static int SetAlternateTranslator(const char *new_language, Translator **alt_translator, char translator_language[20])
{
	// Set alternate translator to a second language
	int new_phoneme_tab;

	if ((new_phoneme_tab = SelectPhonemeTableName(new_language)) >= 0) {
		if ((*alt_translator != NULL) && (strcmp(new_language, translator_language) != 0)) {
			// we already have an alternative translator, but not for the required language, delete it
			DeleteTranslator(*alt_translator);
			*alt_translator = NULL;
		}

		if (*alt_translator == NULL) {
			*alt_translator = SelectTranslator(new_language);
			strcpy(translator_language, new_language);

			if (LoadDictionary(*alt_translator, (*alt_translator)->dictionary_name, 0) != 0) {
				SelectPhonemeTable(voice->phoneme_tab_ix); // revert to original phoneme table
				new_phoneme_tab = -1;
				translator_language[0] = 0;
			}
			(*alt_translator)->phoneme_tab_ix = new_phoneme_tab;
		}
	}
	if (*alt_translator != NULL)
		(*alt_translator)->phonemes_repeat[0] = 0;
	return new_phoneme_tab;
}

int SetTranslator2(const char *new_language)
{
	return SetAlternateTranslator(new_language, &translator2, translator2_language);
}

int SetTranslator3(const char *new_language)
{
	return SetAlternateTranslator(new_language, &translator3, translator3_language);
}

int SetTranslator4(const char *new_language)
{
	return SetAlternateTranslator(new_language, &translator4, translator4_language);
}

static int RaiseCapitalPitch(void)
{
	// indicate a capital letter by raising the pitch, returns the pitch raise or 0
	int pitch_raised;

	if ((option_capitals <= 2) || (embedded_ix >= N_EMBEDDED_LIST-6))
		return 0;

	if (embedded_flag)
		embedded_list[embedded_ix-1] &= ~0x80; // already embedded command before this word, remove terminator
	if ((pitch_raised = option_capitals) == 3)
		pitch_raised = 20; // default pitch raise for capitals
	embedded_list[embedded_ix++] = EMBED_P+0x40+0x80 + (pitch_raised << 8); // raise pitch
	embedded_flag = SFLAG_EMBEDDED;
	return pitch_raised;
}

static void RestoreVoicePhonemeTable(void)
{
	phoneme_input_switched = false;
	SelectPhonemeTable(voice->phoneme_tab_ix);
}

static void StartClauseInVoicePhonemeTable(void)
{
	if (phoneme_input_switched)
		RestoreVoicePhonemeTable();
}

static void EndPhonemeInputSwitch(void)
{
	if (!phoneme_input_switched)
		return;
	RestoreVoicePhonemeTable();
	SetPlist2(&ph_list2[n_ph_list2], phonSWITCH);
	ph_list2[n_ph_list2++].tone_ph = (unsigned char)voice->phoneme_tab_ix;
}

typedef struct {
	char *word;
	WORD_TAB *wtab;
	int wtab_remaining;
	int word_flags;
	int pause_before;
	int pitch_raised;
	int flags;
	int switch_phonemes;
	int copy_len;
	char copy[N_WORD_BYTES+1];
	char replaced[N_WORD_BYTES+1];
	char old_dictionary_name[40];
} WordTranslation;

typedef struct {
	int flags;
	int stress;
	int next_stress;
	int next_tone;
	int srcix;
	int prev_vowel;
	int max_stress;
	int max_stress_ix;
	int found_dict_flag;
	int source_ix;
	bool first_phoneme;
} PhonemeScan;

static void RestoreDictionaryAndTable(const char *old_dictionary_name)
{
	strcpy(dictionary_name, old_dictionary_name);
	SelectPhonemeTable(voice->phoneme_tab_ix);
}

static bool BeginWord(const char *word, WORD_TAB *wtab, int word_flags)
{
	if (word_flags & FLAG_EMBEDDED) {
		wtab[0].flags &= ~FLAG_EMBEDDED; // clear it in case we call TranslateWord2() again for the same word
		embedded_flag = SFLAG_EMBEDDED;

		Word_EmbeddedCmd();
	}

	if (n_ph_list2 >= N_PH_LIST2-2) {
		// No room, can't translate anything
		return false;
	}

	if ((word[0] == 0) || (word_flags & FLAG_DELETE_WORD)) {
		// nothing to translate.  Add a dummy phoneme to carry any embedded commands
		if (embedded_flag) {
			SetPlist2(&ph_list2[n_ph_list2], phonEND_WORD);
			ph_list2[n_ph_list2].wordstress = 0;
			n_ph_list2++;
			embedded_flag = 0;
		}
		word_phonemes[0] = 0;
		return false;
	}

	if (!(word_flags & FLAG_PHONEMES))
		EndPhonemeInputSwitch();

	// We may require up to 7 phonemes, plus the 2 phonemes from the caller, can't translate safely
	return n_ph_list2 < N_PH_LIST2-7-2;
}

static int TranslatePhonemeInput(const char *word)
{
	// The input is in phoneme mnemonics, not language text
	int bad_phoneme;

	if (memcmp(word, "_^_", 3) == 0) {
		SwitchLanguage(word, word_phonemes);
	} else {
		EncodePhonemes(word, word_phonemes, &bad_phoneme);
		ReplaceSwitchNameWithTableNumber(word_phonemes);
	}

	return FLAG_FOUND;
}

static void CopyWordText(WordTranslation *w)
{
	int ix = 0;

	for (;;) {
		char ch = w->word[ix];
		w->copy[ix] = ch;
		if ((ch == ' ') || (ch == 0) || (ix >= N_WORD_BYTES))
			break;
		ix++;
	}
	w->copy_len = ix;
}

static void CombineWithNextWord(Translator *tr, WordTranslation *w)
{
	CombineFlag(tr, w->wtab, w->wtab_remaining, w->word, &w->flags, (unsigned char *)word_phonemes, word_phonemes);
	if ((w->flags & FLAG_SKIPWORDS) && (w->wtab[1].flags & FLAG_FIRST_UPPER) && !(w->word_flags & FLAG_FIRST_UPPER)) {
		// the combined word starts with a preposition, but the capital letter is in the word that follows
		w->word_flags |= FLAG_FIRST_UPPER;
		w->pitch_raised = RaiseCapitalPitch();
	}
}

static void RetranslateInNewLanguage(WordTranslation *w)
{
	// this word uses a different language
	memcpy(w->word, w->copy, w->copy_len);

	const char *new_language = word_phonemes + 1;
	if (new_language[0] == 0)
		new_language = ESPEAKNG_DEFAULT_VOICE;

	w->switch_phonemes = SetTranslator2(new_language);
	if (w->switch_phonemes < 0)
		return;

	// re-translate the word using the new translator
	w->wtab[0].flags |= FLAG_TRANSLATOR2;
	if (w->replaced[2] != 0) {
		w->replaced[0] = 0; // byte before the start of the word
		w->replaced[1] = ' ';
		w->flags = TranslateWordWithBounds(translator2, &w->replaced[1], w->wtab, w->wtab_remaining, NULL, 0);
	} else
		w->flags = TranslateWordWithBounds(translator2, w->word, w->wtab, w->wtab_remaining, &w->replaced[2], 0);
}

static int TranslateInOtherLanguage(WordTranslation *w)
{
	unsigned char *p = (unsigned char *)word_phonemes;

	strcpy(w->old_dictionary_name, dictionary_name);
	for (int switch_attempt = 0; switch_attempt < 2; switch_attempt++) {
		RetranslateInNewLanguage(w);
		if (p[0] != phonSWITCH)
			break;
	}

	if (p[0] == phonSWITCH) {
		RestoreDictionaryAndTable(w->old_dictionary_name);
		return FLAG_SPELLWORD;
	}

	if (w->switch_phonemes < 0) {
		// language code is not recognised or 2nd translator won't translate it
		p[0] = phonSCHWA; // just say something
		p[1] = phonSCHWA;
		p[2] = 0;
	}

	if (w->switch_phonemes == -1) {
		RestoreDictionaryAndTable(w->old_dictionary_name);

		// leave switch_phonemes set, but use the original phoneme table number.
		// This will suppress LOPT_REGRESSIVE_VOICING
		w->switch_phonemes = voice->phoneme_tab_ix; // original phoneme table
	}
	return 0;
}

static void ApplyDictionaryPauses(Translator *tr, WordTranslation *w)
{
	if ((w->flags & FLAG_PAUSE1) && (w->pause_before < 1))
		w->pause_before = 1;
	if ((w->flags & FLAG_PREPAUSE) && !(w->word_flags & (FLAG_LAST_WORD | FLAG_FIRST_WORD)) && !(w->wtab[-1].flags & FLAG_FIRST_WORD) && (tr->prepause_timeout == 0)) {
		// the word is marked in the dictionary list with $pause
		w->pause_before = (w->pause_before < 4) ? 4 : w->pause_before;
		tr->prepause_timeout = 3;
	}
}

// Returns 0 to carry on, otherwise the flags to return from TranslateWord2().
static int TranslateTextWord(Translator *tr, WordTranslation *w)
{
	CopyWordText(w);

	w->replaced[2] = 0;
	w->flags = TranslateWordWithBounds(translator, w->word, w->wtab, w->wtab_remaining, &w->replaced[2], 0);

	if (w->flags & FLAG_SPELLWORD) {
		// re-translate the word as individual letters, separated by spaces
		memcpy(w->word, w->copy, w->copy_len);
		return w->flags;
	}

	if ((w->flags & FLAG_COMBINE) && (w->wtab_remaining > 1) && !(w->wtab[1].flags & FLAG_PHONEMES))
		CombineWithNextWord(tr, w);

	if ((word_phonemes[0] == phonSWITCH) && !(w->flags & FLAG_TEXTMODE)) {
		int spell = TranslateInOtherLanguage(w);
		if (spell)
			return spell;
	}

	if (!(w->word_flags & FLAG_HYPHEN))
		ApplyDictionaryPauses(tr, w);

	if ((option_emphasis >= 3) && (w->pause_before < 1))
		w->pause_before = 1;
	return 0;
}

static void AddLeadingPauses(Translator *tr, int pause_before)
{
	// Each iteration may require up to 1 phoneme
	// and after this loop we may require up to 7 phonemes
	// and our caller requires 2 phonemes
	while ((pause_before > 0) && (n_ph_list2 < N_PH_LIST2-7-2)) {
		// add pause phonemes here. Either because of punctuation (brackets or quotes) in the
		// text, or because the word is marked in the dictionary lookup as a conjunction
		if (pause_before > 1) {
			SetPlist2(&ph_list2[n_ph_list2++], phonPAUSE);
			pause_before -= 2;
		} else {
			SetPlist2(&ph_list2[n_ph_list2++], phonPAUSE_NOLINK);
			pause_before--;
		}
		tr->end_stressed_vowel = 0; // forget about the previous word
		tr->prev_dict_flags[0] = 0;
		tr->prev_dict_flags[1] = 0;
	}
}

// This may require up to 4 phonemes
static void AddCapitalMarkers(const char *word, int word_flags)
{
	if ((option_capitals != 1) || !(word_flags & FLAG_FIRST_UPPER))
		return;

	SetPlist2(&ph_list2[n_ph_list2++], phonPAUSE_SHORT);
	SetPlist2(&ph_list2[n_ph_list2++], phonCAPITAL);
	if ((word_flags & FLAG_ALL_UPPER) && IsAlpha(word[1])) {
		// word > 1 letter and all capitals
		SetPlist2(&ph_list2[n_ph_list2++], phonPAUSE_SHORT);
		SetPlist2(&ph_list2[n_ph_list2++], phonCAPITAL);
	}
}

// This may require up to 1 phoneme
static void AddSwitchBeforeWord(const unsigned char *p, int switch_phonemes)
{
	if (switch_phonemes < 0)
		return;

	if ((p[0] == phonPAUSE) && (p[1] == phonSWITCH)) {
		// the new word starts with a phoneme table switch, so there's no need to switch before it.
		if (ph_list2[n_ph_list2-1].phcode == phonSWITCH) {
			// previous phoneme is also a phonSWITCH, delete it
			n_ph_list2--;
		}
	} else {
		// this word uses a different phoneme table
		if (ph_list2[n_ph_list2-1].phcode == phonSWITCH) {
			// previous phoneme is also a phonSWITCH, just change its phoneme table number
			n_ph_list2--;
		} else
			SetPlist2(&ph_list2[n_ph_list2], phonSWITCH);
		ph_list2[n_ph_list2++].tone_ph = switch_phonemes; // temporary phoneme table number
	}
}

static void AddSwitchPhoneme(unsigned char table, int word_flags)
{
	ph_list2[n_ph_list2].phcode = phonSWITCH;
	ph_list2[n_ph_list2].stresslevel = 0;
	ph_list2[n_ph_list2].sourceix = 0;
	ph_list2[n_ph_list2].synthflags = 0;
	ph_list2[n_ph_list2++].tone_ph = table;
	SelectPhonemeTable(table);
	if (word_flags & FLAG_PHONEMES)
		phoneme_input_switched = (table != voice->phoneme_tab_ix);
}

// don't add stress phonemes codes to the list, but give their stress value to the next vowel phoneme
static void AddStressPhoneme(PhonemeScan *s, const PHONEME_TAB *ph, unsigned char ph_code)
{
	// std_length is used to hold stress number or (if >10) a tone number for a tone language
	if (ph->program == 0) {
		s->next_stress = ph->std_length;
		return;
	}

	// for tone languages, the tone number for a syllable follows the vowel
	if (s->prev_vowel >= 0)
		ph_list2[s->prev_vowel].tone_ph = ph_code;
	else
		s->next_tone = ph_code; // no previous vowel, apply to the next vowel
}

static void AddSyllabicPhoneme(PhonemeScan *s)
{
	// mark the previous phoneme as a syllabic consonant
	s->prev_vowel = n_ph_list2-1;
	ph_list2[s->prev_vowel].synthflags |= SFLAG_SYLLABLE;
	ph_list2[s->prev_vowel].stresslevel = (unsigned char)s->next_stress;
}

static void AddVowelStress(PhonemeScan *s)
{
	s->stress = s->next_stress;
	s->next_stress = 1; // default is 'unstressed'

	if (s->stress >= 4)
		any_stressed_words = true;

	if ((s->prev_vowel >= 0) && (n_ph_list2-1) != s->prev_vowel)
		ph_list2[n_ph_list2-1].stresslevel = (unsigned char)s->stress; // set stress for previous consonant

	ph_list2[n_ph_list2].synthflags |= SFLAG_SYLLABLE;
	s->prev_vowel = n_ph_list2;

	if (s->stress > s->max_stress) {
		s->max_stress = s->stress;
		s->max_stress_ix = n_ph_list2;
	}
	if (s->next_tone != 0) {
		ph_list2[n_ph_list2].tone_ph = (unsigned char)s->next_tone;
		s->next_tone = 0;
	}
}

static void AddPlainPhoneme(const Translator *tr,PhonemeScan *s, unsigned char ph_code, const PHONEME_TAB *ph)
{
	ph_list2[n_ph_list2].phcode = ph_code;
	ph_list2[n_ph_list2].tone_ph = 0;
	ph_list2[n_ph_list2].synthflags = (unsigned short)(embedded_flag | s->found_dict_flag);
	embedded_flag = 0;
	ph_list2[n_ph_list2].sourceix = (unsigned short)s->srcix;
	s->srcix = 0;

	if (ph->type == phVOWEL)
		AddVowelStress(s);
	else if (s->first_phoneme && (tr->prev_dict_flags[0] & FLAG_DOUBLING)) {
		// double the initial consonant if the previous word is marked with a flag
		ph_list2[n_ph_list2].synthflags |= SFLAG_LENGTHEN;
	}

	ph_list2[n_ph_list2].stresslevel = (unsigned char)s->stress;
	n_ph_list2++;
	s->first_phoneme = false;
}

static void AddWordPhoneme(const Translator *tr,PhonemeScan *s, unsigned char ph_code, const PHONEME_TAB *ph)
{
	if (ph->type == phSTRESS)
		AddStressPhoneme(s, ph, ph_code);
	else if (ph_code == phonSYLLABIC)
		AddSyllabicPhoneme(s);
	else if (ph_code == phonLENGTHEN)
		ph_list2[n_ph_list2-1].synthflags |= SFLAG_LENGTHEN;
	else if (ph_code == phonEND_WORD) {
		// a || symbol in a phoneme string was used to indicate a word boundary
		// Don't add this phoneme to the list, but make sure the next phoneme has
		// a newword indication
		s->srcix = s->source_ix+1;
	} else if (ph_code == phonX1) {
		// a language specific action
		s->flags |= FLAG_DOUBLING;
	} else
		AddPlainPhoneme(tr, s, ph_code, ph);
}

static void AddWordPhonemes(const Translator *tr,PhonemeScan *s, const unsigned char *p, int word_flags)
{
	unsigned char ph_code;

	// Each iteration may require up to 1 phoneme
	// and after this loop we may require up to 3 phonemes
	// and our caller requires 2 phonemes
	while (((ph_code = *p++) != 0) && (n_ph_list2 < N_PH_LIST2-3-2)) {
		if (ph_code == 255)
			continue; // unknown phoneme

		// Add the phonemes to the first stage phoneme list (ph_list2)
		const PHONEME_TAB *ph = phoneme_tab[ph_code];
		if (ph == NULL) {
			printf("Invalid phoneme code %d\n", ph_code);
			continue;
		}

		if (ph_code == phonSWITCH)
			AddSwitchPhoneme(*p++, word_flags);
		else
			AddWordPhoneme(tr, s, ph_code, ph);
	}
}

// From here, we may require up to 3 phonemes
static void FinishWord(Translator *tr, const WordTranslation *w, const PhonemeScan *s, PHONEME_LIST2 *plist2)
{
	// This may require up to 1 phoneme
	if (w->word_flags & FLAG_COMMA_AFTER)
		SetPlist2(&ph_list2[n_ph_list2++], phonPAUSE_CLAUSE);

	// don't set new-word if there is a hyphen before it
	if ((w->word_flags & FLAG_HYPHEN) == 0)
		plist2->sourceix = (unsigned short)s->source_ix;

	tr->end_stressed_vowel = 0;
	if ((s->stress >= 4) && (phoneme_tab[ph_list2[n_ph_list2-1].phcode]->type == phVOWEL))
		tr->end_stressed_vowel = 1; // word ends with a stressed vowel

	// This may require up to 1 phoneme
	if (w->switch_phonemes >= 0) {
		// this word uses a different phoneme table, now switch back
		RestoreDictionaryAndTable(w->old_dictionary_name);
		SetPlist2(&ph_list2[n_ph_list2], phonSWITCH);
		ph_list2[n_ph_list2++].tone_ph = voice->phoneme_tab_ix; // original phoneme table number
	}

	// This may require up to 1 phoneme
	if (w->pitch_raised > 0) {
		embedded_list[embedded_ix++] = EMBED_P+0x60+0x80 + (w->pitch_raised << 8); // lower pitch
		SetPlist2(&ph_list2[n_ph_list2], phonPAUSE_SHORT);
		ph_list2[n_ph_list2++].synthflags = SFLAG_EMBEDDED;
	}

	if (s->flags & FLAG_STRESS_END2) {
		// this's word's stress could be increased later
		ph_list2[s->max_stress_ix].synthflags |= SFLAG_PROMOTE_STRESS;
	}

	tr->prev_dict_flags[0] = s->flags;
}

static int TranslateWord2(Translator *tr, char *word, WORD_TAB *wtab, int wtab_remaining, int pause_before)
{
	WordTranslation w = {
		.word = word, .wtab = wtab, .wtab_remaining = wtab_remaining, .word_flags = wtab[0].flags,
		.pause_before = pause_before, .switch_phonemes = -1,
	};
	int len = wtab->length;
	if (len > 31) len = 31;
	// bits 0-10 sourceix, bits 11-15 word length
	PhonemeScan s = { .next_stress = 1, .prev_vowel = -1, .max_stress = -1, .first_phoneme = true,
		.source_ix = (wtab->sourceix & 0x7ff) | (len << 11) };

	if (!BeginWord(word, wtab, w.word_flags))
		return 0;

	// after a $pause word attribute, ignore a $pause attribute on the next two words
	if (tr->prepause_timeout > 0)
		tr->prepause_timeout--;

	// SAYAS_CHARS, SAYAS_GLYPHS, or SAYAS_SINGLECHARS.  Pause between each word.
	if (((option_sayas & 0xf0) == 0x10) && !(w.word_flags & FLAG_FIRST_WORD))
		w.pause_before += 4;

	if (w.word_flags & FLAG_FIRST_UPPER)
		w.pitch_raised = RaiseCapitalPitch();

	unsigned char *p = (unsigned char *)word_phonemes;
	if (w.word_flags & FLAG_PHONEMES) {
		w.flags = TranslatePhonemeInput(word);
	} else {
		int spell = TranslateTextWord(tr, &w);
		if (spell)
			return spell;
	}

	s.flags = w.flags;
	if ((w.flags & FLAG_FOUND) && !(w.flags & FLAG_TEXTMODE))
		s.found_dict_flag = SFLAG_DICTIONARY;

	AddLeadingPauses(tr, w.pause_before);
	PHONEME_LIST2 *plist2 = &ph_list2[n_ph_list2];
	// From here we may require up to 4+1+3 phonemes

	AddCapitalMarkers(word, w.word_flags);
	AddSwitchBeforeWord(p, w.switch_phonemes);

	// remove initial pause from a word if it follows a hyphen
	if ((w.word_flags & FLAG_HYPHEN) && (phoneme_tab[*p]->type == phPAUSE))
		p++;

	if ((p[0] == 0) && (embedded_flag)) {
		// no phonemes.  Insert a very short pause to carry an embedded command
		p[0] = phonPAUSE_VSHORT;
		p[1] = 0;
	}

	AddWordPhonemes(tr, &s, p, w.word_flags);
	FinishWord(tr, &w, &s, plist2);
	return s.flags;
}

static int EmbeddedCommand(unsigned int *source_index_out)
{
	// An embedded command to change the pitch, volume, etc.
	// returns number of commands added to embedded_list

	// pitch,speed,amplitude,expression,reverb,tone,voice,sayas
	const char *commands = "PSARHTIVYMUBF";
	int value = -1;
	int sign = 0;
	unsigned char c;
	char *p;
	int cmd;
	int source_index = *source_index_out;

	c = source[source_index];
	if (c == '+') {
		sign = 0x40;
		source_index++;
	} else if (c == '-') {
		sign = 0x60;
		source_index++;
	}

	if (IsDigit09(source[source_index])) {
		value = atoi(&source[source_index]);
		while (IsDigit09(source[source_index]))
			source_index++;
	}

	c = source[source_index++];
	if (embedded_ix >= (N_EMBEDDED_LIST - 2))
		return 0; // list is full

	if ((p = strchr_w(commands, c)) == NULL)
		return 0;
	cmd = (p - commands)+1;
	if (value == -1) {
		value = embedded_default[cmd];
		sign = 0;
	}

	if (cmd == EMBED_Y) {
		option_sayas2 = value;
		count_sayas_digits = 0;
	}
	if (cmd == EMBED_F) {
		if (value >= 3)
			word_emphasis = FLAG_EMPHASIZED;
		else
			word_emphasis = 0;
	}

	embedded_list[embedded_ix++] = cmd + sign + (value << 8);
	*source_index_out = source_index;
	return 1;
}

static const char *FindReplacementChars(const Translator *tr, const char **pfrom, unsigned int c, const char *next, int *ignore_next_n)
{
	const char *from = *pfrom;
	while ( !is_str_totally_null(from, 4) ) {
		unsigned int fc = 0; // from character
		unsigned int nc = c; // next character
		const char *match_next = next;

		*pfrom = from;

		from += utf8_in((int *)&fc, from);
		if (nc == fc) {
			if (*from == 0) return from + 1;

			bool matched = true;
			int nmatched = 0;
			while (*from != 0) {
				from += utf8_in((int *)&fc, from);

				match_next += utf8_in((int *)&nc, match_next);
				nc = towlower2(nc, tr);

				if (nc != fc)
					matched = false;
				else
					nmatched++;
			}

			if (matched) {
				*ignore_next_n = nmatched;
				return from + 1;
			}
		}

		// replacement 'from' string (skip the remaining part, if any)
		while (*from != '\0') from++;
		from++;

		// replacement 'to' string
		while (*from != '\0') from++;
		from++;
	}
	return NULL;
}

// handle .replace rule in xx_rules file
static int SubstituteChar(const Translator *tr, unsigned int c, unsigned int next_in, const char *next, int *insert, int *wordflags)
{
	unsigned int new_c, c2 = ' ', c_lower;
	int upper_case = 0;

	static int ignore_next_n = 0;
	// After a replacement of two or more characters by two (for example Arabic
	// fatha + shadda > shadda + fatha), the second replacement character is
	// inserted and comes through here before the source characters to skip:
	// let it pass, then skip the source characters.
	static bool pass_inserted = false;
	if (pass_inserted) {
		pass_inserted = false;
		return c;
	}
	if (ignore_next_n > 0) {
		ignore_next_n--;
		return 8;
	}

	if (c == 0) return 0;

	const char *from = (const char *)tr->langopts.replace_chars;
	if (from == NULL)
		return c;

	// there is a list of character codes to be substituted with alternative codes

	if (iswupper(c_lower = c)) {
		c_lower = towlower2(c, tr);
		upper_case = 1;
	}

	const char *to = FindReplacementChars(tr, &from, c_lower, next, &ignore_next_n);
	if (to == NULL)
		return c; // no substitution

	if (option_phonemes & espeakPHONEMES_TRACE)
		fprintf(f_trans, "Replace: %s > %s\n", from, to);

	to += utf8_in((int *)&new_c, to);
	if (*to != 0) {
		// there is a second character to be inserted
		// don't convert the case of the second character unless the next letter is also upper case
		to += utf8_in((int *)&c2, to);
		if (upper_case && iswupper(next_in))
			c2 = ucd_toupper(c2);
		*insert = c2;
		if (ignore_next_n > 0)
			pass_inserted = true;
	}

	if (upper_case)
		new_c = ucd_toupper(new_c);

	*wordflags |= FLAG_CHAR_REPLACED;
	return new_c;
}

static int NormalizeStyledLatin(unsigned int c)
{
	// Map a stylized Latin letter or digit to plain ASCII so it is read as
	// text instead of spelled out as a Unicode codepoint. Covers the
	// Mathematical Alphanumeric Symbols (bold, italic, script, fraktur,
	// double-struck, sans-serif, monospace), the Letterlike Symbols that fill
	// the holes in that block, and the fullwidth Latin forms. Returns 0 if c
	// is not one of these.

	// Mathematical Alphanumeric Symbols
	if (c >= 0x1d400 && c <= 0x1d7ff) {
		if (c >= 0x1d7ce)
			return '0' + (c - 0x1d7ce) % 10; // five styles of digits 0-9
		if (c <= 0x1d6a3) {
			// 13 styles of 52 letters, each laid out A-Z then a-z
			int o = (c - 0x1d400) % 52;
			return o < 26 ? 'A' + o : 'a' + (o - 26);
		}
		if (c == 0x1d6a4) return 'i'; // italic dotless i
		if (c == 0x1d6a5) return 'j'; // italic dotless j
		return 0; // Greek styles (1d6a8..1d7cd): left unchanged
	}

	// Fullwidth Latin letters and digits
	if (c >= 0xff21 && c <= 0xff3a) return 'A' + (c - 0xff21);
	if (c >= 0xff41 && c <= 0xff5a) return 'a' + (c - 0xff41);
	if (c >= 0xff10 && c <= 0xff19) return '0' + (c - 0xff10);

	// Letters reserved in the math block because they are unified with the
	// Letterlike Symbols block; the Letterlike codepoint is what appears.
	switch (c) {
	case 0x210e: return 'h'; // italic small h (PLANCK CONSTANT)
	case 0x212c: return 'B'; case 0x2130: return 'E'; case 0x2131: return 'F';
	case 0x210b: return 'H'; case 0x2110: return 'I'; case 0x2112: return 'L';
	case 0x2133: return 'M'; case 0x211b: return 'R'; // script capitals
	case 0x212f: return 'e'; case 0x210a: return 'g'; case 0x2134: return 'o'; // script small
	case 0x212d: return 'C'; case 0x210c: return 'H'; case 0x2111: return 'I';
	case 0x211c: return 'R'; case 0x2128: return 'Z'; // fraktur capitals
	case 0x2102: return 'C'; case 0x210d: return 'H'; case 0x2115: return 'N';
	case 0x2119: return 'P'; case 0x211a: return 'Q'; case 0x211d: return 'R';
	case 0x2124: return 'Z'; // double-struck capitals
	}
	return 0;
}

// Afrikaans and Dutch: an apostrophe before a separate 'n or 't becomes a schwa (U+0259).
// Returns 0 when the apostrophe stays.
static int ApostropheSchwa(const Translator *tr, char *chr_ptr, int prev_in, unsigned int c, unsigned int next_in)
{
	int next2;

	if ((c != '\'') || iswalpha(prev_in))
		return 0;
	utf8_in(&next2, &chr_ptr[1]);
	if (!IsSpace(next2))
		return 0;
	if ((next_in == 'n') && (tr->translator_name == L('a', 'f'))) {
		// n preceded by either apostrophe or U2019 "right single quotation mark"
		chr_ptr[0] = ' '; // delete the n
		return 0x0259;
	}
	if ((next_in == 'n') || (next_in == 't'))
		return 0x0259; // Dutch, [@n] and [@t]
	return 0;
}

static int TranslateChar(const Translator *tr, char *chr_ptr, int prev_in, unsigned int c, unsigned int next_in, int *insert, int *wordflags)
{
	// To allow language specific examination and replacement of characters

	int code;

	int styled = NormalizeStyledLatin(c);
	if (styled != 0)
		return styled;

	static const unsigned char hangul_compatibility[0x34] = {
		0,  0x00, 0x01, 0xaa, 0x02, 0xac, 0xad, 0x03,
		0x04, 0x05, 0xb0, 0xb1, 0xb2, 0xb3, 0xb4, 0xb4,
		0xb6, 0x06, 0x07, 0x08, 0xb9, 0x09, 0x0a, 0xbc,
		0x0c, 0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x61,
		0x62, 0x63, 0x64, 0x65, 0x66, 0x67, 0x68, 0x69,
		0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x71,
		0x72, 0x73, 0x74, 0x75
	};

	// check for Korean Hangul letters
	if (((code = c - 0xac00) >= 0) && (c <= 0xd7af)) {
		// break a syllable hangul into 2 or 3 individual jamo
		int initial = (code/28)/21;
		int medial = (code/28) % 21;
		int final = code % 28;

		if (initial == 11) {
			// null initial
			c = medial + 0x1161;
			if (final > 0)
				*insert = final + 0x11a7;
		} else {
			// extract the initial and insert the remainder with a null initial
			c = initial + 0x1100;
			*insert = (11*28*21) + (medial*28) + final + 0xac00;
		}
		return c;
	} else if (((code = c - 0x3130) >= 0) && (code < 0x34)) {
		// Hangul compatibility jamo
		return hangul_compatibility[code] + 0x1100;
	}

	if ((tr->translator_name == L('a', 'f')) || (tr->translator_name == L('n', 'l'))) {
		int schwa = ApostropheSchwa(tr, chr_ptr, prev_in, c, next_in);
		if (schwa != 0)
			return schwa;
	}
	// handle .replace rule in xx_rules file
	return SubstituteChar(tr, c, next_in, chr_ptr, insert, wordflags);
}

static const char *const UCase_ga[] = { "bp", "bhf", "dt", "gc", "hA", "mb", "nd", "ng", "ts", "tA", "nA", NULL };

static int UpperCaseInWord(Translator *tr, char *word, int c)
{
	if (tr->translator_name == L('g', 'a')) {
		int ix;
		const char *p;

		for (ix = 0;; ix++) {
			int len;
			if ((p = UCase_ga[ix]) == NULL)
				break;

			len = strlen(p);
			if ((word[-len] == ' ') && (memcmp(&word[-len+1], p, len-1) == 0)) {
				if ((c == p[len-1]) || ((p[len-1] == 'A') && IsVowel(tr, c)))
					return 1;
			}
		}
	}
	return 0;
}

// The clause parser keeps a bracket or quote on the word, as in "(€".
static bool StartsWithBracket(const char *word)
{
	int c;
	int len = utf8_in(&c, word);
	return IsBracket(c) && (word[len] != ' ');
}

static bool IsCurrencySymbolWord(const char *word)
{
	int c;
	while (StartsWithBracket(word))
		word += utf8_in(&c, word);
	int len = utf8_in(&c, word);
	return (ucd_lookup_category(c) == UCD_CATEGORY_Sc) && (word[len] == ' ');
}

// sourceix and length already exclude brackets, which have no source index.
// The bracket's pause stays at this position, before the amount that moves here.
static void DetachBrackets(const Translator *tr, const char *sbuf, WORD_TAB *word)
{
	int c;
	if (!StartsWithBracket(&sbuf[word->start]))
		return;
	do {
		word->start += utf8_in(&c, &sbuf[word->start]);
	} while (StartsWithBracket(&sbuf[word->start]));
	if (word->pre_pause < tr->langopts.param[LOPT_BRACKET_PAUSE])
		word->pre_pause = (unsigned char)tr->langopts.param[LOPT_BRACKET_PAUSE];
}

#define WORD_POSITION_FLAGS (FLAG_FIRST_WORD | FLAG_LAST_WORD | FLAG_EMBEDDED | FLAG_HAS_DOT | FLAG_COMMA_AFTER)

static WORD_TAB MovedWord(WORD_TAB text, const WORD_TAB *position)
{
	text.flags = (text.flags & ~WORD_POSITION_FLAGS) | (position->flags & WORD_POSITION_FLAGS);
	text.pre_pause = position->pre_pause;
	return text;
}

static void SwapWords(WORD_TAB *a, WORD_TAB *b)
{
	const WORD_TAB old_a = *a;
	*a = MovedWord(*b, a);
	*b = MovedWord(old_a, b);
}

// The clause parser splits the range 5-10 into "5 - 10".
static bool IsRangeHyphen(const char *word)
{
	return (word[0] == '-') && (word[1] == ' ') && IsDigit09(word[-2]) && IsDigit09(word[2]);
}

// IsRangeHyphen(&word[-2]) reads back to word[-4].
#define CONTINUES_NUMBER_LOOKBACK 4

// The clause parser splits 1.000,50 into "1. 000,50", so a digit group that
// follows a separator directly, or a range hyphen, continues the number before it.
static bool ContinuesNumber(const Translator *tr, const char *sbuf, unsigned int start)
{
	if (start < CONTINUES_NUMBER_LOOKBACK)
		return false;
	const char *word = &sbuf[start];
	if (IsRangeHyphen(word) || IsRangeHyphen(&word[-2]))
		return true;
	return IsDigit09(word[0]) && IsDigit09(word[-3])
	       && ((word[-2] == tr->langopts.thousands_sep) || (word[-2] == tr->langopts.decimal_sep));
}

// Returns the index the symbol moved to.
static int MoveSymbolAfterNumber(const Translator *tr, const char *sbuf, WORD_TAB *words, int word_count, int symbol)
{
	int ix = symbol;
	DetachBrackets(tr, sbuf, &words[ix]);
	do {
		SwapWords(&words[ix], &words[ix+1]);
		ix++;
	} while ((ix < word_count-1) && ContinuesNumber(tr, sbuf, words[ix+1].start));
	return ix;
}

static void MoveCurrencyAfterNumber(const Translator *tr, const char *sbuf, WORD_TAB *words, int word_count)
{
	int ix = 0;
	while (ix < word_count-1) {
		if (IsCurrencySymbolWord(&sbuf[words[ix].start]) && IsDigit09(sbuf[words[ix+1].start]))
			ix = MoveSymbolAfterNumber(tr, sbuf, words, word_count, ix);
		ix++;
	}
}

typedef struct {
	short charix[N_TR_SOURCE+4];
	WORD_TAB words[N_CLAUSE_WORDS];
	char sbuf[N_TR_SOURCE * 3]; // a Hangul syllable (3 bytes) can become 3 jamo (9 bytes)
	int charix_top;
	int word_count; // index into words
	int ix; // write position in sbuf
	unsigned int source_index;
	unsigned int prev_source_index;
	int source_index_word;
	int c;
	int cc;
	int prev_in;
	int prev_in_save;
	int prev_out;
	int prev_out2;
	int next_in;
	int next_in_nbytes;
	int char_inserted;
	int pre_pause_add;
	int all_upper_case;
	int alpha_count;
	int word_flags;
	int next_word_flags;
	int embedded_count;
	int letter_count;
	bool finished;
	bool single_quoted;
	bool phoneme_mode;
	bool space_inserted;
	bool syllable_marked;
	bool decimal_sep_count;
} ClauseScan;

typedef struct {
	bool join;
	bool split;
} EmojiSplit;

typedef struct {
	char buf[150];
	WORD_TAB wtab[N_CLAUSE_WORDS]; // copy of 'words', when splitting numbers into parts
	int wtab_count;
	char *end;
} NumberParts;

static void BeginClause(void)
{
	embedded_ix = 0;
	embedded_read = 0;
	embedded_start = 0;
	pre_pause = 0;
	any_stressed_words = false;
	StartClauseInVoicePhonemeTable();

	if ((clause_start_char = count_characters) < 0)
		clause_start_char = 0;
	clause_start_word = count_words + 1;
}

static int ReadClauseText(Translator *tr, ClauseScan *s, int *tone)
{
	for (int ix = 0; ix < N_TR_SOURCE; ix++)
		s->charix[ix] = 0;
	s->charix_top = 0;
	MAKE_MEM_UNDEFINED(&source, sizeof(source));
	int terminator = ReadClause(tr, source, s->charix, &s->charix_top, N_TR_SOURCE, tone, clause.voice_change_name);
	clause.reported_terminator = terminator;

	if (*tone == 0)
		*tone = (terminator & CLAUSE_INTONATION_TYPE) >> 12; // tone type not overridden in ReadClause, use default

	s->charix[s->charix_top+1] = 0;
	s->charix[s->charix_top+2] = 0x7fff;
	s->charix[s->charix_top+3] = 0;
	return terminator;
}

static int ClausePauseMs(int terminator)
{
	int clause_pause = (terminator & CLAUSE_PAUSE) * 10; // mS
	if (terminator & CLAUSE_PAUSE_LONG)
		clause_pause = clause_pause * 32; // pause value is *320mS not *10mS
	return clause_pause;
}

// Returns true when this clause starts a sentence.
static bool BeginSentence(Translator *tr, int *terminator, int *clause_pause)
{
	const char *p = source;
	bool new_sentence2;

	while ((*p != 0) && isspace2(*p))
		p++;

	if (*p == 0) {
		// No characters except spaces. This is not a sentence.
		// Don't add this pause, just make up the previous pause to this value;
		*clause_pause -= max_clause_pause;
		if (*clause_pause < 0)
			*clause_pause = 0;

		if (new_sentence)
			*terminator |= CLAUSE_TYPE_SENTENCE; // carry forward an end-of-sentence indicator
		max_clause_pause += *clause_pause;
		new_sentence2 = false;
	} else {
		max_clause_pause = *clause_pause;
		new_sentence2 = new_sentence;
	}
	tr->clause_terminator = *terminator;

	if (new_sentence2) {
		count_sentences++;
		if (skip_sentences > 0) {
			skip_sentences--;
			if (skip_sentences == 0)
				skipping_text = false;
		}
	}
	return new_sentence2;
}

static void ResetClauseTranslation(Translator *tr)
{
	MAKE_MEM_UNDEFINED(&ph_list2, sizeof(ph_list2));
	memset(&ph_list2[0], 0, sizeof(ph_list2[0]));
	ph_list2[0].phcode = phonPAUSE_SHORT;

	n_ph_list2 = 1;
	tr->prev_last_stress = 0;
	tr->prepause_timeout = 0;
	tr->expect_verb = 0;
	tr->expect_noun = 0;
	tr->expect_past = 0;
	tr->expect_verb_s = 0;
	tr->phonemes_repeat_count = 0;
	tr->end_stressed_vowel = 0;
	tr->prev_dict_flags[0] = 0;
	tr->prev_dict_flags[1] = 0;
}

static void InitClauseScan(ClauseScan *s)
{
	s->word_count = 0;
	s->source_index = 0;
	s->source_index_word = 0;
	s->cc = 0;
	s->prev_out = ' ';
	s->prev_in_save = 0;
	s->char_inserted = 0;
	s->pre_pause_add = 0;
	s->all_upper_case = FLAG_ALL_UPPER;
	s->alpha_count = 0;
	s->finished = false;
	s->single_quoted = false;
	s->phoneme_mode = false;
	s->embedded_count = 0;
	s->letter_count = 0;
	s->space_inserted = false;
	s->syllable_marked = false;
	s->decimal_sep_count = false;
	s->word_flags = 0;
	s->next_word_flags = 0;

	s->sbuf[0] = 0;
	s->sbuf[1] = ' ';
	s->sbuf[2] = ' ';
	s->ix = 3;
	s->prev_in = ' ';

	s->words[0].start = (unsigned short)s->ix;
	s->words[0].flags = 0;
	s->words[0].length = (unsigned char)CalcWordLength(s->source_index, s->charix_top, s->charix, s->words, 0);
}

static void ReadNextChar(const Translator *tr,ClauseScan *s)
{
	s->prev_out2 = s->prev_out;
	utf8_in2(&s->prev_out, &s->sbuf[s->ix-1], 1);

	if (tr->langopts.tone_numbers && IsDigit09(s->prev_out) && IsAlpha(s->prev_out2)) {
		// tone numbers can be part of a word, consider them as alphabetic
		s->prev_out = 'a';
	}

	if (s->prev_in_save != 0) {
		s->prev_in = s->prev_in_save;
		s->prev_in_save = 0;
	} else if (s->source_index > 0)
		utf8_in2(&s->prev_in, &source[s->source_index-1], 1);

	s->prev_source_index = s->source_index;

	if (s->char_inserted) {
		s->c = s->char_inserted;
		s->char_inserted = 0;
	} else {
		s->source_index += utf8_in(&s->cc, &source[s->source_index]);
		s->c = s->cc;
	}

	if (s->c == 0) {
		s->finished = true;
		s->c = ' ';
		s->next_in = ' ';
		s->next_in_nbytes = 0;
	} else
		s->next_in_nbytes = utf8_in(&s->next_in, &source[s->source_index]);
}

// Returns true when an embedded command was consumed, so the caller reads the next character.
static bool HandleEmbedded(ClauseScan *s)
{
	if (s->c != CTRL_EMBEDDED)
		return false;

	int srcix = s->source_index-1;
	if (s->prev_in != ' ') {
		s->c = ' ';
		s->prev_in_save = s->c;
		s->source_index--;
		return false;
	}

	s->embedded_count += EmbeddedCommand(&s->source_index);
	s->prev_in_save = s->prev_in;
	// replace the embedded command by spaces
	memset(&source[srcix], ' ', s->source_index-srcix);
	s->source_index = srcix;
	return true;
}

static void ApplySayAsKey(const Translator *tr,ClauseScan *s)
{
	if ((option_sayas2 != SAYAS_KEY) || (s->c == ' '))
		return;

	if ((s->prev_in == ' ') && (s->next_in == ' '))
		option_sayas2 = SAYAS_SINGLE_CHARS; // single character, speak its name
	s->c = towlower2(s->c, tr);
}

static void ScanPhonemeMode(ClauseScan *s)
{
	s->all_upper_case = FLAG_PHONEMES;

	if ((s->c == ']') && (s->next_in == ']')) {
		s->phoneme_mode = false;
		s->source_index++;
		s->c = ' ';
	}
}

static void ScanSayAsDigits(ClauseScan *s)
{
	if (iswdigit(s->c)) {
		count_sayas_digits++;
		if (count_sayas_digits > (option_sayas2 & 0xf)) {
			// break after the specified number of digits
			s->c = ' ';
			s->space_inserted = true;
			count_sayas_digits = 0;
		}
	} else {
		count_sayas_digits = 0;
		if (iswdigit(s->prev_out)) {
			s->c = ' ';
			s->space_inserted = true;
		}
	}
}

static void NormalizeSpecialChars(ClauseScan *s)
{
	if ((s->c == 0x92) || (s->c == 0xb4) || (s->c == 0x2019) || (s->c == 0x2032))
		s->c = '\''; // 'microsoft' quote or sexed closing single quote, or prime - possibly used as apostrophe

	if (((s->c == 0x2018) || (s->c == '?')) && IsAlpha(s->prev_out) && IsAlpha(s->next_in)) {
		// ? between two letters may be a smart-quote replaced by ?
		s->c = '\'';
	}

	if (s->c == CHAR_EMPHASIS) {
		// this character is a marker that the previous word is the focus of the clause
		s->c = ' ';
		s->word_flags |= FLAG_FOCUS;
	}

	if (s->c == CHAR_COMMA_BREAK) {
		s->c = ' ';
		s->word_flags |= FLAG_COMMA_AFTER;
	}
}

// A tone number, an emoji joiner or an emoji tag stays inside the word.
static bool StaysInWord(const Translator *tr, const ClauseScan *s)
{
	if (tr->langopts.tone_numbers && IsDigit09(s->c) && !IsDigit09(s->next_in))
		return true;
	if ((s->c == 0x200d) && IsEmoji(s->prev_out) && IsEmoji(s->next_in))
		return true; // lets a ZWJ sequence match a multi-codepoint emoji dictionary entry
	return IsEmojiTag(s->c) && IsEmoji(s->prev_out); // tag characters of an emoji tag sequence
}

// allow certain punctuation within a word (usually only apostrophe)
static void EndWordAtPunctuation(const Translator *tr, ClauseScan *s)
{
	if (IsAlpha(s->c) || IsSpace(s->c) || (wcschr(tr->punct_within_word, s->c) != 0))
		return;
	if (!IsAlpha(s->prev_out) || StaysInWord(tr, s))
		return;

	s->c = ' '; // ensure we have an end-of-word terminator
	s->space_inserted = true;
}

static void TerminateDigitString(ClauseScan *s)
{
	if (iswdigit(s->prev_out)) {
		if (!iswdigit(s->c) && (s->c != '.') && (s->c != ',') && (s->c != ' ')) {
			s->c = ' '; // terminate digit string with a space
			s->space_inserted = true;
		}
	} else if (s->prev_in == ',') {
		// Workaround for several consecutive commas: replace current character with space
		if (s->c == ',')
			s->c = ' ';
	} else
		s->decimal_sep_count = false;
}

static bool StartPhonemeMode(ClauseScan *s)
{
	if (s->c != '[')
		return false;
	if ((s->next_in != '\002') && !((s->next_in == '[') && option_phoneme_input))
		return false;

	//  "[\002" is used internally to start phoneme mode
	s->phoneme_mode = true;
	s->source_index++;
	return true;
}

static int CountRegionalIndicators(const ClauseScan *s)
{
	int n_ri = 0;
	int ri_pos = s->ix;

	while (ri_pos > (int)s->words[s->word_count].start) {
		int wc_ri;
		utf8_in2(&wc_ri, &s->sbuf[ri_pos-1], 1);
		if (!IsRegionalIndicator(wc_ri))
			break;
		n_ri++;
		ri_pos -= 4; // a regional indicator is 4 bytes in UTF-8
	}
	return n_ri;
}

// Adjacent emoji split into separate words unless one is a skin tone modifier or completes a flag.
// Without the split the whole run fails its dictionary lookup and is spelled out codepoint by codepoint.
static bool EmojiNeedsSplit(const ClauseScan *s)
{
	if (IsEmojiModifier(s->c))
		return false; // skin tone modifier, part of the preceding emoji
	if (IsRegionalIndicator(s->c) && IsRegionalIndicator(s->prev_out))
		return (CountRegionalIndicators(s) & 1) == 0; // a flag is exactly two regional indicators
	return true;
}

static EmojiSplit ClassifyEmoji(const ClauseScan *s)
{
	EmojiSplit e = { false, false };

	if ((s->prev_out == 0x200d) && IsEmoji(s->c)) {
		// continue the emoji sequence only if the word began with an emoji;
		// a stray word-initial ZWJ must not absorb the following emoji
		int wc_first;
		utf8_in(&wc_first, &s->sbuf[s->words[s->word_count].start]);
		e.join = IsEmoji(wc_first);
	} else if (IsEmoji(s->c) && IsEmoji(s->prev_out))
		e.split = EmojiNeedsSplit(s);
	return e;
}

// A letter from a script foreign to the base language starts its own word.
// Foreign-ness compares the alphabet offset to letter_bits_offset, not alphabet identity,
// so the language's own ranges outside the alphabet table (Greek Extended) stay joined.
static bool StartsNewWord(Translator *tr, const ClauseScan *s, bool emoji_split)
{
	const ALPHABET *alpha_c = AlphabetFromChar(s->c);
	const ALPHABET *alpha_prev = AlphabetFromChar(s->prev_out);
	bool c_foreign = (alpha_c != NULL) && (alpha_c->offset != tr->letter_bits_offset);
	bool prev_foreign = (alpha_prev != NULL) && (alpha_prev->offset != tr->letter_bits_offset);

	return emoji_split || !IsAlpha(s->prev_out) || ShouldSplitIdeographs(tr, s->c, s->prev_out) ||
	       (IsEmoji(s->c) != IsEmoji(s->prev_out)) || (c_foreign != prev_foreign);
}

static void StartLetterWord(const Translator *tr, ClauseScan *s)
{
	if (wcschr(tr->punct_within_word, s->prev_out) == 0)
		s->letter_count = 0; // don't reset count for an apostrophe within a word

	if ((s->prev_out != ' ') && (wcschr(tr->punct_within_word, s->prev_out) == 0)) {
		// start of word, insert space if not one there already
		s->c = ' ';
		s->space_inserted = true;

		if (!IsBracket(s->prev_out)) // ?? perhaps only set FLAG_NOSPACE for . - /  (hyphenated words, URLs, etc)
			s->next_word_flags |= FLAG_NOSPACE;
		return;
	}

	if (iswupper(s->c))
		s->word_flags |= FLAG_FIRST_UPPER;

	if ((s->prev_out == ' ') && iswdigit(s->sbuf[s->ix-2]) && !iswdigit(s->prev_in)) {
		// word, following a number, but with a space between
		// Add an extra space, to distinguish "2 a" from "2a"
		s->sbuf[s->ix++] = ' ';
		s->words[s->word_count].start++;
	}
}

// Don't mix native and Latin characters in the same word.
static void SplitMixedScripts(const Translator *tr, ClauseScan *s)
{
	if (s->c == ' ')
		return;

	s->letter_count++;
	if (tr->letter_bits_offset <= 0)
		return;

	bool latin_after_native = (s->c < 0x250) && (s->prev_out >= tr->letter_bits_offset);
	bool native_after_latin = (s->c >= tr->letter_bits_offset) && (s->letter_count > 1) && (s->prev_out < 0x250);
	if ((latin_after_native || native_after_latin) && IsAlpha(s->prev_out)) {
		s->c = ' ';
		s->space_inserted = true;
		s->word_flags |= FLAG_HYPHEN_AFTER;
		s->next_word_flags |= FLAG_HYPHEN;
	}
}

static void MarkCapsSyllable(ClauseScan *s)
{
	if (s->syllable_marked == false) {
		s->char_inserted = s->c;
		s->c = 0x2c8; // stress marker
		s->syllable_marked = true;
	}
}

static void SplitUpperToLower(const Translator *tr, ClauseScan *s)
{
	int next2_in;
	utf8_in(&next2_in, &source[s->source_index + s->next_in_nbytes]);

	if ((tr->translator_name == L('n', 'l')) && (s->letter_count == 2) && (s->c == 'j') && (s->prev_in == 'I'))
		return; // Dutch words may capitalise initial IJ, don't split

	if ((s->prev_out != ' ') && IsAlpha(next2_in)) {
		// changing from upper to lower case, start new word at the last uppercase, if 3 or more letters
		s->c = ' ';
		s->space_inserted = true;
		s->prev_in_save = s->c;
		s->next_word_flags |= FLAG_NOSPACE;
	}
}

static void SplitAtCaseChange(Translator *tr, ClauseScan *s)
{
	if (iswlower(s->prev_in)) {
		// lower case followed by upper case, possibly CamelCase
		if ((s->prev_out != ' ') && UpperCaseInWord(tr, &s->sbuf[s->ix], s->c) == 0) {
			// start a new word
			s->c = ' ';
			s->space_inserted = true;
			s->prev_in_save = s->c;
		}
	} else if ((s->c != ' ') && iswupper(s->prev_in) && iswlower(s->next_in))
		SplitUpperToLower(tr, s);
}

static void TrackLowerCase(const Translator *tr, ClauseScan *s)
{
	if (!s->all_upper_case || (s->letter_count <= 2)) {
		s->all_upper_case = 0;
		return;
	}

	// Flag as plural only English
	if (tr->translator_name == L('e', 'n') && (s->c == 's') && (s->next_in == ' ')) {
		s->c = ' ';
		s->all_upper_case |= FLAG_HAS_PLURAL;

		if (s->sbuf[s->ix-1] == '\'')
			s->sbuf[s->ix-1] = ' ';
	} else
		s->all_upper_case = 0; // current word contains lower case letters, not "'s"
}

static void TrackCase(Translator *tr, ClauseScan *s)
{
	if (!iswupper(s->c)) {
		TrackLowerCase(tr, s);
		return;
	}

	s->c = towlower2(s->c, tr);
	if (tr->langopts.param[LOPT_CAPS_IN_WORD])
		MarkCapsSyllable(s);
	else
		SplitAtCaseChange(tr, s);
}

static void ScanLetter(Translator *tr, ClauseScan *s)
{
	s->alpha_count++;

	EmojiSplit emoji = ClassifyEmoji(s);
	if (!emoji.join && StartsNewWord(tr, s, emoji.split))
		StartLetterWord(tr, s);

	SplitMixedScripts(tr, s);
	TrackCase(tr, s);
}

static void HyphenBetweenWords(ClauseScan *s)
{
	if (s->prev_out != ' ') {
		// previous 'word' not yet ended (not alpha or numeric), start new word now.
		s->c = ' ';
		s->space_inserted = true;
		return;
	}

	// A hyphen between words is treated as a space.
	// After other punctuation it joins nothing, so the next word keeps its word boundary.
	if (IsAlpha(s->prev_in) || iswalnum(s->prev_in)) {
		s->word_flags |= FLAG_HYPHEN;
		if (s->word_count > 0)
			s->words[s->word_count-1].flags |= FLAG_HYPHEN_AFTER;
	}
	s->c = ' ';
}

static void ScanHyphen(ClauseScan *s)
{
	if (!IsSpace(s->prev_in) && IsAlpha(s->next_in))
		HyphenBetweenWords(s);
	else if ((s->prev_in == ' ') && (s->next_in == ' ')) {
		// ' - ' dash between two spaces, treat as pause
		s->c = ' ';
		s->pre_pause_add = 4;
	} else if (s->next_in == '-') {
		// double hyphen, treat as pause
		s->source_index++;
		s->c = ' ';
		s->pre_pause_add = 4;
	} else if ((s->prev_out == ' ') && IsAlpha(s->prev_out2) && !IsAlpha(s->prev_in)) {
		// insert extra space between a word + space + hyphen, to distinguish 'a -2' from 'a-2'
		s->sbuf[s->ix++] = ' ';
		s->words[s->word_count].start++;
	}
}

static void ScanDot(ClauseScan *s)
{
	if (s->prev_out == '.') {
		// multiple dots, separate by spaces. Note >3 dots has been replaced by ellipsis
		s->c = ' ';
		s->space_inserted = true;
	} else if ((s->word_count > 0) && !(s->words[s->word_count-1].flags & FLAG_NOSPACE) && IsAlpha(s->prev_in)) {
		// dot after a word, with space following, probably an abbreviation
		s->words[s->word_count-1].flags |= FLAG_HAS_DOT;

		if (IsSpace(s->next_in) || (s->next_in == '-'))
			s->c = ' '; // remove the dot if it's followed by a space or hyphen, so that it's not pronounced
	}
}

static void ApostropheAsQuote(ClauseScan *s)
{
	if ((s->prev_out == 's') && (s->single_quoted == false)) {
		// looks like apostrophe after an 's'
		s->c = ' ';
		return;
	}

	s->single_quoted = IsSpace(s->prev_out);
	s->pre_pause_add = 4; // single quote
	s->c = ' ';
}

// The apostrophe is part of the word: between two letters, in an abbreviation (eg. u.s.a.'s),
// or at the start or end of a word when the language allows it.
static bool ApostropheInWord(const Translator *tr, const ClauseScan *s)
{
	if (((s->prev_in == '.' && s->next_in == 's') || iswalnum(s->prev_in)) && IsAlpha(s->next_in))
		return true;
	if ((tr->langopts.param[LOPT_APOSTROPHE] & 1) && IsAlpha(s->next_in))
		return true;
	return (tr->langopts.param[LOPT_APOSTROPHE] & 2) && IsAlpha(s->prev_in);
}

static void ScanApostrophe(const Translator *tr, ClauseScan *s)
{
	if (ApostropheInWord(tr, s))
		s->single_quoted = false;
	else if ((wcschr(tr->char_plus_apostrophe, s->prev_in) != 0) && (s->prev_out2 == ' ')) {
		// consider single character plus apostrophe as a word
		s->single_quoted = false;
		if (s->next_in == ' ')
			s->source_index++; // skip following space
	} else
		ApostropheAsQuote(s);
}

static void ScanDigit(const Translator *tr, ClauseScan *s)
{
	if (tr->langopts.tone_numbers && IsAlpha(s->prev_out) && !IsDigit(s->next_in))
		return;

	if ((s->prev_out != ' ') && !iswdigit(s->prev_out)) {
		if ((s->prev_out != tr->langopts.decimal_sep) || ((s->decimal_sep_count == true) && (tr->langopts.decimal_sep == ','))) {
			s->c = ' ';
			s->space_inserted = true;
		} else
			s->decimal_sep_count = true;
	} else if ((s->prev_out == ' ') && IsAlpha(s->prev_out2) && !IsAlpha(s->prev_in)) {
		// insert extra space between a word and a number, to distinguish 'a 2' from 'a2'
		s->sbuf[s->ix++] = ' ';
		s->words[s->word_count].start++;
	}
}

static void ScanByCharClass(Translator *tr, ClauseScan *s)
{
	if (IsAlpha(s->c))
		ScanLetter(tr, s);
	else if (s->c == '-')
		ScanHyphen(s);
	else if (s->c == '.')
		ScanDot(s);
	else if (s->c == '\'')
		ScanApostrophe(tr, s);
	else if (lookupwchar(breaks, s->c) != 0)
		s->c = ' '; // various characters to treat as space
	else if (iswdigit(s->c))
		ScanDigit(tr, s);
}

// Returns true when the character is dropped or starts phoneme mode, so the caller reads the next one.
static bool ScanWordChar(Translator *tr, ClauseScan *s)
{
	NormalizeSpecialChars(s);

	// language specific character translations
	s->c = TranslateChar(tr, &source[s->source_index], s->prev_in, s->c, s->next_in, &s->char_inserted, &s->word_flags);
	if (s->c == 8)
		return true; // ignore this character

	if ((s->c == 0xfe0e) || (s->c == 0xfe0f))
		return true; // variation selector (text/emoji presentation style), not spoken;
		             // emoji dictionary keys are stripped of these at compile time to match

	if (s->char_inserted)
		s->next_in = s->char_inserted;

	EndWordAtPunctuation(tr, s);
	TerminateDigitString(s);
	if (StartPhonemeMode(s))
		return true;

	ScanByCharClass(tr, s);
	return false;
}

// Returns true when the character is dropped or starts phoneme mode, so the caller reads the next one.
static bool ScanChar(Translator *tr, ClauseScan *s)
{
	if (s->phoneme_mode)
		ScanPhonemeMode(s);
	else if ((option_sayas2 & 0xf0) == SAYAS_DIGITS)
		ScanSayAsDigits(s);
	else if ((option_sayas2 & 0x10) == 0) // speak as words
		return ScanWordChar(tr, s);
	return false;
}

static int CountWordChars(const ClauseScan *s)
{
	int j = 0;
	int k = s->source_index - 1;

	while ((k >= s->source_index_word) && (s->charix[k] != 0)) {
		if (s->charix[k] > 0) // don't count initial bytes of multi-byte character
			j++;
		k--;
	}
	return j;
}

static void CommitWord(ClauseScan *s)
{
	WORD_TAB *w = &s->words[s->word_count];

	if (s->embedded_count > 0) {
		// there are embedded commands before this word
		embedded_list[embedded_ix-1] |= 0x80; // terminate list of commands for this word
		w->flags |= FLAG_EMBEDDED;
		s->embedded_count = 0;
	}
	if (s->alpha_count == 0)
		s->all_upper_case &= ~FLAG_ALL_UPPER;
	w->pre_pause = (unsigned char)pre_pause;
	w->flags |= (s->all_upper_case | s->word_flags | word_emphasis);

	if (pre_pause > 0) {
		// insert an extra space before the word, to prevent influence from previous word across the pause
		int j;
		for (j = s->ix; j > w->start; j--)
			s->sbuf[j] = s->sbuf[j-1];
		s->sbuf[j] = ' ';
		w->start++;
		s->ix++;
	}

	s->word_count++;
	s->words[s->word_count].start = (unsigned short)s->ix;
	s->words[s->word_count].flags = 0;
	s->words[s->word_count].length = (unsigned char)CalcWordLength(s->source_index, s->charix_top, s->charix, s->words, s->word_count);

	s->word_flags = s->next_word_flags;
	s->next_word_flags = 0;
	pre_pause = 0;
	s->all_upper_case = FLAG_ALL_UPPER;
	s->alpha_count = 0;
	s->syllable_marked = false;
}

// Returns true for a repeated space, so the caller reads the next character.
static bool EndWord(ClauseScan *s)
{
	if (s->prev_out == ' ') {
		s->word_flags |= FLAG_MULTIPLE_SPACES;
		return true; // multiple spaces
	}

	if ((s->cc == 0x09) || (s->cc == 0x0a))
		s->next_word_flags |= FLAG_MULTIPLE_SPACES; // tab or newline, not a simple space

	if (s->space_inserted)
		s->words[s->word_count].length = (unsigned char)CountWordChars(s);

	s->source_index_word = s->source_index;

	// end of 'word'
	s->sbuf[s->ix++] = ' ';

	if ((s->word_count < N_CLAUSE_WORDS-1) && (s->ix > s->words[s->word_count].start))
		CommitWord(s);

	if (s->space_inserted) {
		s->source_index = s->prev_source_index; // rewind to the previous character
		s->char_inserted = 0;
		s->space_inserted = false;
	}
	return false;
}

static void AppendChar(ClauseScan *s)
{
	if (s->ix < (int)sizeof(s->sbuf) - 4)
		s->ix += utf8_out(s->c, &s->sbuf[s->ix]);
}

static void ScanClauseText(Translator *tr, ClauseScan *s)
{
	while (!s->finished && (s->ix < (int)sizeof(s->sbuf) - 1)) {
		ReadNextChar(tr, s);

		if (HandleEmbedded(s))
			continue;
		ApplySayAsKey(tr, s);
		if (ScanChar(tr, s))
			continue;

		if (IsSpace(s->c)) {
			if (EndWord(s))
				continue;
		} else
			AppendChar(s);

		if (s->pre_pause_add > pre_pause)
			pre_pause = s->pre_pause_add;
		s->pre_pause_add = 0;
	}
}

static void MarkLastWord(ClauseScan *s, int terminator)
{
	int ix = s->word_count-1;
	while ((ix > 0) && (IsBracket(s->sbuf[s->words[ix].start])))
		ix--; // the last word is a bracket, mark the previous word as last
	s->words[ix].flags |= FLAG_LAST_WORD;

	// FLAG_NOSPACE check to avoid recognizing  .mr  -mr
	if ((terminator & CLAUSE_DOT_AFTER_LAST_WORD) && !(s->words[s->word_count-1].flags & FLAG_NOSPACE))
		s->words[s->word_count-1].flags |= FLAG_HAS_DOT;
}

static void FinishScan(Translator *tr, ClauseScan *s, int terminator)
{
	if ((s->word_count == 0) && (s->embedded_count > 0)) {
		// add a null 'word' to carry the embedded command flag
		embedded_list[embedded_ix-1] |= 0x80;
		s->words[s->word_count].flags |= FLAG_EMBEDDED;
		s->word_count = 1;
	}

	tr->clause_end = &s->sbuf[s->ix-1];
	s->sbuf[s->ix] = 0;
	s->words[0].pre_pause = 0; // don't add extra pause at beginning of clause
	s->words[s->word_count].pre_pause = 8;
	if (s->word_count > 0)
		MarkLastWord(s, terminator);
	s->words[0].flags |= FLAG_FIRST_WORD;

	if (tr->langopts.numbers2 & NUM2_CURRENCY_AFTER)
		MoveCurrencyAfterNumber(tr, s->sbuf, s->words, s->word_count);
}

// Languages with 100000 numbers.  Remove thousands separators so that we can insert them again later.
// Each separator also consumes a following "word", so the word index advances.
static void JoinThousands(const Translator *tr, int *ix, char *word)
{
	char number_buf[150];
	char *pn = number_buf;
	const char *pw = word;

	while (pn < &number_buf[sizeof(number_buf)-20]) {
		if (iswdigit(*pw))
			*pn++ = *pw++;
		else if ((*pw == tr->langopts.thousands_sep) && (pw[1] == ' ')
		           && iswdigit(pw[2]) && (pw[3] != ' ') && (pw[4] != ' ')) { // don't allow only 1 or 2 digits in the final part
			pw += 2;
			(*ix)++; // skip "word"
		} else {
			int nx = (int)(pw - word);
			memset(word, ' ', nx);
			nx = pn - number_buf;
			memcpy(word, number_buf, nx);
			break;
		}
	}
}

static char *AddNumberGroupBreak(const Translator *tr, const ClauseScan *s, int ix, NumberParts *np, char *pn, int nw, int nx)
{
	memcpy(&np->wtab[nw], &s->words[ix], sizeof(WORD_TAB)); // copy the 'words' entry for each word of numbers

	if (tr->langopts.thousands_sep != ' ')
		*pn++ = tr->langopts.thousands_sep;
	*pn++ = ' ';

	if ((s->words[ix].flags & FLAG_INDIVIDUAL_DIGITS) == 0) {
		if (tr->langopts.break_numbers & (1 << (nx-1))) {
			// the next group only has 1 digits, make it three
			*pn++ = '0';
			*pn++ = '0';
		}
		if (tr->langopts.break_numbers & (1 << (nx-2))) {
			// the next group only has 2 digits (eg. Indian languages), make it three
			*pn++ = '0';
		}
	}
	return pn;
}

// Word is entirely digits: insert commas and break into 3 digit "words".
static void BuildNumberParts(const Translator *tr, ClauseScan *s, int ix, const char *word, int n_digits, NumberParts *np)
{
	int nw = 0;
	const char *pw = word;
	char *pn = &np->buf[3];
	int nx = n_digits;

	np->buf[0] = ' ';
	np->buf[1] = ' ';
	np->buf[2] = ' ';

	if ((n_digits > tr->langopts.max_digits) || (word[0] == '0'))
		s->words[ix].flags |= FLAG_INDIVIDUAL_DIGITS;

	while (pn < &np->buf[sizeof(np->buf)-20] && nw < N_CLAUSE_WORDS-2) {
		char c = *pw++;
		if (!IsDigit09((unsigned char)c) && ((unsigned char)c != tr->langopts.decimal_sep))
			break;

		*pn++ = c;
		nx--;
		if ((nx > 0) && (nx < 32) && (tr->langopts.break_numbers & (1U << nx))) {
			pn = AddNumberGroupBreak(tr, s, ix, np, pn, nw, nx);
			nw++;
		}
	}
	pw--;
	memcpy(&np->wtab[nw], &s->words[ix], sizeof(WORD_TAB)*2); // the original number word, and the word after it
	np->wtab_count = nw + 2;

	for (int j = 1; j <= nw; j++)
		np->wtab[j].flags &= ~(FLAG_MULTIPLE_SPACES | FLAG_EMBEDDED); // don't use these flags for subsequent parts when splitting a number

	// include the next few characters, in case there are an ordinal indicator or other suffix
	strncpy(pn, pw, 16);
	pn[16] = 0;
	np->end = pn;
}

static int TranslateNumberParts(Translator *tr, ClauseScan *s, int ix, NumberParts *np)
{
	int dict_flags = 0;
	int nw = 0;

	for (char *pw = &np->buf[3]; pw < np->end && nw < N_CLAUSE_WORDS;) {
		// keep wflags for each part, for FLAG_HYPHEN_AFTER
		dict_flags = TranslateWord2(tr, pw, &np->wtab[nw], np->wtab_count - nw, s->words[ix].pre_pause);
		nw++;
		while (pw < np->end) {
			char c = *pw++;
			if (c == ' ')
				break;
		}
		s->words[ix].pre_pause = 0;
	}
	return dict_flags;
}

static int TranslateNumberWord(Translator *tr, ClauseScan *s, int ix, const char *word, int n_digits)
{
	NumberParts np;

	BuildNumberParts(tr, s, ix, word, n_digits, &np);
	return TranslateNumberParts(tr, s, ix, &np);
}

// redo the word, speaking single letters
static void SpellWord(Translator *tr, ClauseScan *s, int ix, const char *word)
{
	char number_buf[150];
	int c_temp;

	for (const char *pw = word; *pw != ' ';) {
		memset(number_buf, 0, sizeof(number_buf));
		memset(number_buf+1, ' ', 9);
		int nx = utf8_in(&c_temp, pw);
		memcpy(&number_buf[3], pw, nx);
		TranslateWord2(tr, &number_buf[3], &s->words[ix], s->word_count - ix, 0);
		pw += nx;
	}
}

static int TranslateSingleWord(Translator *tr, ClauseScan *s, int ix, char *word, int terminator, int *clause_pause, int *tone)
{
	pre_pause = 0;

	int dict_flags = TranslateWord2(tr, word, &s->words[ix], s->word_count - ix, s->words[ix].pre_pause);

	if (pre_pause > s->words[ix+1].pre_pause) {
		s->words[ix+1].pre_pause = (unsigned char)pre_pause;
		pre_pause = 0;
	}

	if (dict_flags & FLAG_SPELLWORD)
		SpellWord(tr, s, ix, word);

	if ((dict_flags & (FLAG_ALLOW_DOT | FLAG_NEEDS_DOT)) && (ix == s->word_count - 1 - dictionary_skipwords) && (terminator & CLAUSE_DOT_AFTER_LAST_WORD)) {
		// probably an abbreviation such as Mr. or B. rather than end of sentence
		*clause_pause = 10;
		*tone = 4;
	}
	return dict_flags;
}

// dictionary indicates skip next word(s)
static void SkipFollowingWords(ClauseScan *s, int ix)
{
	while (dictionary_skipwords > 0) {
		// Mark only words that exist in this clause. Cancelling the whole
		// skip when it runs past the end also un-skips the words that do
		// exist, so Arabic "د.ج" was read with an extra "jim".
		if (ix + dictionary_skipwords < s->word_count)
			s->words[ix+dictionary_skipwords].flags |= FLAG_DELETE_WORD;
		dictionary_skipwords--;
	}
}

// Counts the word and returns true while it lies before the requested start position.
static bool IsSkippedWord(void)
{
	count_words++;
	if (skip_words > 0) {
		skip_words--;
		if (skip_words == 0)
			skipping_text = false;
	}
	return skipping_text;
}

// A number word can absorb the words after it, so this also advances ix.
static void TranslateClauseWord(Translator *tr, ClauseScan *s, int *ix, int terminator, int *clause_pause, int *tone)
{
	current_alphabet = NULL;

	// digits should have been converted to Latin alphabet ('0' to '9')
	char *word = &s->sbuf[s->words[*ix].start];

	if (iswdigit(word[0]) && (tr->langopts.break_numbers != BREAK_THOUSANDS))
		JoinThousands(tr, ix, word);

	int n_digits;
	for (n_digits = 0; iswdigit(word[n_digits]); n_digits++) // count consecutive digits
		;

	int dict_flags;
	if (n_digits > 4 && n_digits <= 32)
		dict_flags = TranslateNumberWord(tr, s, *ix, word, n_digits);
	else
		dict_flags = TranslateSingleWord(tr, s, *ix, word, terminator, clause_pause, tone);

	if (dict_flags & FLAG_SKIPWORDS)
		SkipFollowingWords(s, *ix);
	(*ix)++;
}

static void TranslateClauseWords(Translator *tr, ClauseScan *s, int terminator, int *clause_pause, int *tone)
{
	// Each TranslateWord2 may require up to 7 phonemes
	// and after this loop we require 2 phonemes
	int ix = 0;
	while ((ix < s->word_count) && (n_ph_list2 < N_PH_LIST2-7-2)) {
		if (IsSkippedWord()) {
			ix++;
			continue;
		}
		TranslateClauseWord(tr, s, &ix, terminator, clause_pause, tone);
	}
}

static void EndClause(const ClauseScan *s, int terminator, int clause_pause, int tone, bool starts_sentence)
{
	if (embedded_read < embedded_ix) {
		// any embedded commands not yet processed?
		Word_EmbeddedCmd();
	}

	if (Eof() && !SplitCharPending() && ((s->word_count == 0) || (option_endpause == 0)))
		clause_pause = 10;

	clause.next = 1;
	clause.terminator = terminator;
	clause.tone = tone;
	clause.pause = clause_pause;
	clause.embedded_count = s->embedded_count;
	clause.source_index = s->source_index;
	clause.starts_sentence = starts_sentence;

	new_sentence = (terminator & CLAUSE_TYPE_SENTENCE) != 0;
}

// Translate the next clause of the input into ph_list2.
static void TranslateWholeClause(Translator *tr)
{
	ClauseScan s;
	int tone;

	MAKE_MEM_UNDEFINED(&clause.voice_change_name, sizeof(clause.voice_change_name));
	BeginClause();

	int terminator = ReadClauseText(tr, &s, &tone);
	int clause_pause = ClausePauseMs(terminator);
	bool starts_sentence = BeginSentence(tr, &terminator, &clause_pause);

	ResetClauseTranslation(tr);
	InitClauseScan(&s);
	ScanClauseText(tr, &s);
	FinishScan(tr, &s, terminator);
	TranslateClauseWords(tr, &s, terminator, &clause_pause, &tone);
	EndClause(&s, terminator, clause_pause, tone, starts_sentence);
	tr->clause_end = NULL;
}

// A piece ends before a word, if one starts within the limit.
static int FindPieceEnd(int start, int room)
{
	if (n_ph_list2 - start <= room)
		return n_ph_list2;

	int limit = (room < N_PIECE_LIMIT) ? room : N_PIECE_LIMIT;
	for (int end = start + limit - 1; end > start; end--) {
		if (ph_list2[end].sourceix)
			return end;
	}
	return start + limit;
}

// The phoneme table which is in effect before ph_list2[end].
static int TableAt(const Translator *tr, int end)
{
	for (int ix = end - 1; ix > 0; ix--) {
		if (ph_list2[ix].phcode == phonSWITCH)
			return ph_list2[ix].tone_ph;
	}
	return tr->phoneme_tab_ix;
}

static void AddSwitch(int table)
{
	ph_piece[n_ph_piece++] = (PHONEME_LIST2) { .phcode = phonSWITCH, .tone_ph = (unsigned char)table };
}

// A temporary language switch which spans a cut is closed, then reopened in the next piece.
static void LoadPiece(const Translator *tr, int start, int end)
{
	MAKE_MEM_UNDEFINED(&ph_piece, sizeof(ph_piece));
	ph_piece[0] = ph_list2[0];
	n_ph_piece = 1;
	if (TableAt(tr, start) != tr->phoneme_tab_ix)
		AddSwitch(TableAt(tr, start));

	memcpy(&ph_piece[n_ph_piece], &ph_list2[start], (end - start) * sizeof(ph_piece[0]));
	n_ph_piece += end - start;
	if ((end < n_ph_list2) && (TableAt(tr, end) != tr->phoneme_tab_ix))
		AddSwitch(tr->phoneme_tab_ix);

	// terminate the piece with 2 PAUSE phonemes
	for (int ix = 0; ix < 2; ix++)
		ph_piece[n_ph_piece++] = (PHONEME_LIST2) { .phcode = phonPAUSE, .sourceix = (unsigned short)clause.source_index };
}

static int CountWordEvents(void)
{
	int count = 0;
	for (int ix = 1; ix < n_phoneme_list; ix++)
		count += (phoneme_list[ix].newword & PHLIST_START_OF_WORD) != 0;
	return count;
}

// A group of embedded commands ends with bit 7.
static int SkipEmbeddedGroup(int used)
{
	while (used < embedded_ix) {
		unsigned int command = embedded_list[used];
		used++;
		if (command & 0x80)
			break;
	}
	return used;
}

// Each flagged phoneme consumes one group of commands.
static int FindNextEmbeddedStart(void)
{
	int used = embedded_start;
	for (int ix = 1; ix < n_phoneme_list; ix++) {
		if (phoneme_list[ix].synthflags & SFLAG_EMBEDDED)
			used = SkipEmbeddedGroup(used);
	}
	return used;
}

// An earlier piece ends as a clause which ReadClause() cut short: no pause or intonation.
static bool TryPiece(Translator *tr, int end)
{
	bool last = end == n_ph_list2;
	tr->clause_terminator = last ? clause.terminator : CLAUSE_NONE;
	LoadPiece(tr, clause.next, end);
	return MakePhonemeList(tr, last ? clause.pause : 0, (clause.next == 1) && clause.starts_sentence);
}

// Retries with a shorter piece if the phonemes of this one do not all fit in phoneme_list.
static void ListNextPiece(Translator *tr)
{
	// a whole clause may fill the piece, apart from its first and 2 last pauses
	int room = (clause.next == 1) ? N_PHONEME_LIST - 3 : N_PIECE_LIMIT;
	int end = FindPieceEnd(clause.next, room);
	while (!TryPiece(tr, end) && (end - clause.next > 1))
		end = FindPieceEnd(clause.next, (end - clause.next) * 3 / 4);
	clause.next = end;
}

static void MakeNextPiece(Translator *tr)
{
	clause.continued = clause.next != 1;
	if (clause.continued) {
		embedded_start = clause.next_embedded_start;
		clause_start_word += clause.word_events;
	}

	ListNextPiece(tr);
	bool last = clause.next == n_ph_list2;
	phoneme_list[N_PHONEME_LIST].ph = NULL;// recognize end of phoneme_list array, in Generate()
	phoneme_list[N_PHONEME_LIST].sourceix = 1;

	if (last && clause.embedded_count) { // ???? is this needed
		phoneme_list[n_phoneme_list-2].synthflags = SFLAG_EMBEDDED;
		embedded_list[embedded_ix-1] |= 0x80;
		embedded_list[embedded_ix] = 0x80;
	}
	clause.word_events = CountWordEvents();
	clause.next_embedded_start = FindNextEmbeddedStart();
}

bool ClauseIsPending(void)
{
	return clause.next < n_ph_list2;
}

bool ClauseIsContinued(void)
{
	return clause.continued;
}

void DiscardPendingClause(void)
{
	clause.next = n_ph_list2;
}

// Same as TranslateClause except we also get the clause terminator used (full stop, comma, etc.).
// Used by espeak_TextToPhonemesWithTerminator.
// A clause too long for phoneme_list is returned in several pieces, see ClauseIsPending().
void TranslateClauseWithTerminator(Translator *tr, int *tone_out, char **voice_change, int *terminator_out)
{
	if (tr == NULL)
		return;

	if (!ClauseIsPending())
		TranslateWholeClause(tr);

	MakeNextPiece(tr);
	bool last = clause.next == n_ph_list2;
	int terminator = tr->clause_terminator;

	if (terminator_out != NULL)
		*terminator_out = last ? clause.reported_terminator : CLAUSE_NONE;
	if (tone_out != NULL)
		*tone_out = last ? clause.tone : (CLAUSE_NONE & CLAUSE_INTONATION_TYPE) >> 12;

	if (voice_change != NULL) {
		// return new voice name if an embedded voice change command terminated the clause
		if (terminator & CLAUSE_TYPE_VOICE_CHANGE)
			*voice_change = clause.voice_change_name;
		else
			*voice_change = NULL;
	}
}

void TranslateClause(Translator *tr, int *tone_out, char **voice_change)
{
	TranslateClauseWithTerminator(tr, tone_out, voice_change, NULL);
}

static int CalcWordLength(int source_index, int charix_top, short int *charix, WORD_TAB *words, int word_count) {
	int j;
	int k;

	for (j = source_index; j < charix_top && charix[j] <= 0; j++); // skip blanks
	words[word_count].sourceix = charix[j];
	k = 0;
	while (charix[j] != 0) {
		// count the number of characters (excluding multibyte continuation bytes)
		if (charix[j++] != -1)
			k++;
	}
	return k;
	}

static void CombineFlag(Translator *tr, WORD_TAB *wtab, int wtab_remaining, char *word, int *flags, unsigned char *p, char *phonemes_out) {
	// combine a preposition with the following word


	int sylimit; // max. number of syllables in a word to be combined with a preceding preposition
	sylimit = tr->langopts.param[LOPT_COMBINE_WORDS];


	char *p2;
	p2 = word;
	while (*p2 != ' ') p2++;

	bool ok = true;
	int c_word2;

	if (wtab_remaining <= 1)
		ok = false;

	utf8_in(&c_word2, p2+1); // first character of the next word;

	if (!iswalpha(c_word2))
		ok = false;

	int flags2[2];
    flags2[0] = 0;


	if (ok) {
		char ph_buf[N_WORD_PHONEMES];
		strcpy(ph_buf, phonemes_out);

		flags2[0] = TranslateWordWithBounds(tr, p2+1, wtab+1, wtab_remaining-1, NULL, 0);
		if ((flags2[0] & FLAG_WAS_UNPRONOUNCABLE) || (phonemes_out[0] == phonSWITCH))
			ok = false;

		if ((sylimit & 0x100) && ((flags2[0] & FLAG_ALT_TRANS) == 0)) {
			// only if the second word has $alt attribute
			ok = false;
		}

		if ((sylimit & 0x200) && (wtab_remaining > 1) && ((wtab+1)->flags & FLAG_LAST_WORD)) {
			// not if the next word is end-of-sentence
			ok = false;
		}

		if (ok == false)
			strcpy(phonemes_out, ph_buf);
	}

	if (ok) {
		*p2 = '-'; // replace next space by hyphen
		wtab[0].flags &= ~FLAG_ALL_UPPER; // prevent it being considered an abbreviation
		*flags = TranslateWordWithBounds(translator, word, wtab, wtab_remaining, NULL, 0); // translate the combined word
		if ((sylimit > 0) && (CountSyllables(p) > (sylimit & 0x1f))) {
			// revert to separate words
			*p2 = ' ';
			*flags = TranslateWordWithBounds(translator, word, wtab, wtab_remaining, NULL, 0);
		} else {
			if (*flags == 0)
				*flags = flags2[0]; // no flags for the combined word, so use flags from the second word eg. lang-hu "nem december 7-e"
			*flags |= FLAG_SKIPWORDS;
			dictionary_skipwords = 1;
		}
	}
}

static void EncodeTableSwitch(char *out, const char *name, size_t len)
{
	char lang_name[12];
	int table = -1;

	if (len == 0) {
		name = ESPEAKNG_DEFAULT_VOICE;
		len = strlen(name);
	}
	if (len < sizeof(lang_name)) {
		for (size_t ix = 0; ix < len; ix++)
			lang_name[ix] = (char)tolower((unsigned char)name[ix]);
		lang_name[len] = 0;
		table = LookupPhonemeTable(lang_name);
	}

	out[0] = 0;
	if (table > 0) {
		out[0] = phonSWITCH;
		out[1] = (char)table;
		out[2] = 0;
	}
}

static void SwitchLanguage(const char *word, char *out)
{
	const char *name = word + 3;
	EncodeTableSwitch(out, name, strcspn(name, " |"));
	if (out[0] == phonSWITCH)
		SelectPhonemeTable((unsigned char)out[1]);
}

static void ReplaceSwitchNameWithTableNumber(char *phonemes)
{
	char *sw = strchr(phonemes, phonSWITCH);

	if (sw != NULL)
		EncodeTableSwitch(sw, sw + 1, strcspn(sw + 1, "|"));
}

void InitText(int control)
{
	count_sentences = 0;
	count_words = 0;
	end_character_position = 0;
	skip_sentences = 0;
	skip_marker[0] = 0;
	skip_words = 0;
	skip_characters = 0;
	skipping_text = false;
	new_sentence = true;

	option_sayas = 0;
	option_sayas2 = 0;
	option_emphasis = 0;
	word_emphasis = 0;
	embedded_flag = 0;

	InitText2();

	if ((control & espeakKEEP_NAMEDATA) == 0)
		InitNamedata();
}
