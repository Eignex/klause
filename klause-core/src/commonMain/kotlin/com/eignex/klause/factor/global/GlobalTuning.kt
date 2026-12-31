package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the global factors, in one place so that each can be read against the others.

// Structured moves offered per proposal, and the attempts allowed for each of them; emission stops once reached.

@InternalKlauseApi
const val GLOBAL_STRUCTURED_MOVE_CAP: Int = 4

@InternalKlauseApi
const val GLOBAL_MOVE_ATTEMPT_STRIDE: Int = 6

// Repairs: the values offered to one variable, and the swaps or steps offered when no value is free; wider domains
// are sampled and extra swaps are skipped for that call.
@InternalKlauseApi
const val ALL_DIFFERENT_REPAIR_TARGETS: Int = 4

@InternalKlauseApi
const val ALL_DIFFERENT_MAX_REPAIR_SWAPS: Int = 2

@InternalKlauseApi
const val ALL_DIFFERENT_TUPLES_REPAIR_CAP: Int = 4

@InternalKlauseApi
const val GCC_SLACK_TARGETS: Int = 4

// Both the number of rows and each row's degree are bounded by the node count.
// Larger matchings use transient storage without displacing the state's scratch.
@InternalKlauseApi
const val RETAINED_AFFINE_GRAPH_NODES: Int = 512

// Occurrences of an index variable beyond which NValue moves do not retarget it.
@InternalKlauseApi
const val NVALUE_MAX_INDEX_OCCURRENCES: Int = 256

// Moves that eliminate one value class of an NValue; exceeding any cap skips the candidate or stops proposing for
// that call.
@InternalKlauseApi
const val NVALUE_ELIMINATION_MAX_MOVES: Int = 4

@InternalKlauseApi
const val NVALUE_ELIMINATION_MAX_ATTEMPTS: Int = 24

@InternalKlauseApi
const val NVALUE_ELIMINATION_MAX_COORDINATES: Int = 32

@InternalKlauseApi
const val NVALUE_ELIMINATION_MAX_SPLIT_TARGETS: Int = 32

@InternalKlauseApi
const val NVALUE_ELIMINATION_MAX_REPAIR_DEPTH: Int = 8

@InternalKlauseApi
const val NVALUE_ELIMINATION_MAX_COMPLETED_PARTS: Int = 128

// Completion of such a move through the clauses, channels and elements it reaches; exceeding any cap declines that
// completion proposal.
@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_FACTOR_VISITS: Int = 512

@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_WRITES: Int = 32

@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_FOLD_DEPTH: Int = 4

@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_FOLD_VISITS: Int = 32

@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_PREDICATE_TERMS: Int = 32

@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_TARGET_CLASSES: Int = 32

@InternalKlauseApi
const val NVALUE_COMPLETION_MAX_INDEX_POSITIONS: Int = 256
