package com.eignex.klause.factor.table

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the extensional factors, in one place so that each can be read against the others.

// Structured moves offered per proposal, and the attempts allowed for each of them; emission stops once reached.
// The first pair replaces one symbol on an accepting path, the second jumps to another tuple.

@InternalKlauseApi
const val AUTOMATON_STRUCTURED_MOVE_CAP: Int = 4

@InternalKlauseApi
const val AUTOMATON_MOVE_ATTEMPT_STRIDE: Int = 6

@InternalKlauseApi
const val TABLE_STRUCTURED_JUMP_CAP: Int = 4

@InternalKlauseApi
const val TABLE_JUMP_ATTEMPT_STRIDE: Int = 4

// Repairs offered for one violated factor, and the array positions searched for another index; emission stops once
// reached.
@InternalKlauseApi
const val ELEMENT_MAX_EXTRA_REPAIRS: Int = 2

@InternalKlauseApi
const val ELEMENT_MAX_EXTRA_POSITIONS: Int = 32

// Widest interior range that a conflict table removes value by value; wider interior intervals keep endpoint trimming.
@InternalKlauseApi
const val CONFLICT_TABLE_INTERIOR_PRUNE_CAP: ULong = 64UL

// Smallest tuple count for which an extensional support index is built; smaller tables run plain STR2 scans.
@InternalKlauseApi
const val TABLE_SUPPORT_INDEX_MIN_TUPLES: Int = 128

// The bitset support map is sized to the column span; wider columns take the value-keyed path.
@InternalKlauseApi
const val TABLE_MAX_BITSET_SPAN: Long = 1L shl 24

// Largest scratch arrays that a state keeps between calls; larger scratch is allocated transiently.
@InternalKlauseApi
const val TABLE_RETAINED_COLUMNS: Int = 4096

@InternalKlauseApi
const val TABLE_RETAINED_WORDS: Int = 65536
