package com.eignex.klause.factor.table

// Every tuning constant of the extensional factors, in one place so that each can be read against the others.

// Structured moves offered per proposal, and the attempts allowed for each of them; emission stops once reached.
// The first pair replaces one symbol on an accepting path, the second jumps to another tuple.
internal const val AUTOMATON_STRUCTURED_MOVE_CAP: Int = 4
internal const val AUTOMATON_MOVE_ATTEMPT_STRIDE: Int = 6
internal const val TABLE_STRUCTURED_JUMP_CAP: Int = 4
internal const val TABLE_JUMP_ATTEMPT_STRIDE: Int = 4

// Repairs offered for one violated factor, and the array positions searched for another index; emission stops once
// reached.
internal const val SPARSE_REGULAR_MAX_REPAIR_MOVES: Int = 4
internal const val ELEMENT_MAX_EXTRA_REPAIRS: Int = 2
internal const val ELEMENT_MAX_EXTRA_POSITIONS: Int = 32

// Above these sizes `structuralReduce` returns `Unchanged` in presolve and leaves filtering to search propagation.
internal const val TABLE_REDUCE_TUPLE_CAP: Int = 4096
internal const val MDD_MINIMIZE_RECORD_CAP: Int = 100_000

// Widest interior range that a conflict table removes value by value; wider interior intervals keep endpoint trimming.
internal const val CONFLICT_TABLE_INTERIOR_PRUNE_CAP: ULong = 64UL

// Smallest tuple count for which an extensional support index is built; smaller tables run plain STR2 scans.
internal const val TABLE_SUPPORT_INDEX_MIN_TUPLES: Int = 128

// The bitset support map is sized to the column span; wider columns take the value-keyed path.
internal const val TABLE_MAX_BITSET_SPAN: Long = 1L shl 24

// Largest scratch arrays that a state keeps between calls; larger scratch is allocated transiently.
internal const val TABLE_RETAINED_COLUMNS: Int = 4096
internal const val TABLE_RETAINED_WORDS: Int = 65536
internal const val SPARSE_REGULAR_MAX_RETAINED: Int = 1 shl 16
