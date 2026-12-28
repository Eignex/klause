package com.eignex.klause.solver.neighborhood

// Every tuning constant of the exact neighborhoods and joint repair, in one place so that each can be read against the
// others.

// Companion searches: work offered to one slice; unfinished work yields and resumes on the next slice.
internal const val COMPANION_SLICE_WORK: Long = 5_000L

// Neighborhood selection of joint repair: free integers and selection visits bound one proposal (remaining integers
// stay pinned for that proposal); models exceeding the index-entry cap decline preparation and retire the companion.
internal const val REPAIR_MAX_FREE_INTEGERS: Int = 32
internal const val REPAIR_MAX_SELECTION_VISITS: Int = 8192
internal const val REPAIR_MAX_INDEX_ENTRIES: Int = 1_048_576

// Exact joint repair: exceeding slice time or work pauses and resumes on the next slice; exceeding the refuted-
// condition cap evicts the oldest cached condition; exceeding entry, bit, or byte caps runs the query uncached.
internal const val REPAIR_QUERY_SLICE_MILLIS: Long = 10L
internal const val REPAIR_QUERY_SLICE_WORK: Long = 64L
internal const val REPAIR_MAX_REFUTED_CONDITIONS: Int = 4
internal const val REPAIR_MAX_REFUTATION_ENTRIES: Int = 4096
internal const val REPAIR_MAX_REFUTATION_SCALAR_BITS: Int = 4096
internal const val REPAIR_MAX_REFUTATION_BYTES: Long = 1_048_576L

// Numerical joint repair. A dive may take a node per integer and Boolean plus the slack, within the
// minimum and maximum; exceeding nodes or backtracks aborts that dive and moves to the next proposal. Reaching
// REPAIR_MAX_STALLED_CAPTURES without capture progress, or exceeding REPAIR_PRE_INCUMBENT_MAX_FAILED_PROPOSALS
// consecutive failed neighborhood proposals after first-witness dives without any incumbent, declines and retires
// the companion arm so complete portfolio arms keep the remaining schedule share. Across the 39-problem MIPLIB/OR-Lib
// MIP cohort, every pre-incumbent witness accepted by joint repair succeeded within 24 proposals while unproductive
// runs spun past 1,000 proposals; 64 gives >2.5x headroom above the highest observed winning count.
internal const val REPAIR_DIVE_MIN_NODES: Int = 256
internal const val REPAIR_DIVE_MAX_NODES: Int = 1024
internal const val REPAIR_DIVE_NODE_SLACK: Int = 64
internal const val REPAIR_DIVE_MAX_BACKTRACKS: Int = 16
internal const val REPAIR_MAX_STALLED_CAPTURES: Int = 4
internal const val REPAIR_PRE_INCUMBENT_MAX_FAILED_PROPOSALS: Int = 64

// Diagnostic record of joint repair: exceeding any cap drops further diagnostic records without affecting search.
internal const val REPAIR_OBSERVATION_MAX_RECORDS: Int = 64
internal const val REPAIR_OBSERVATION_MAX_ENTRIES: Int = 16_384
internal const val REPAIR_OBSERVATION_MAX_BYTES: Long = 1_048_576L
internal const val REPAIR_OBSERVATION_MAX_SCALAR_BITS: Int = 4096
