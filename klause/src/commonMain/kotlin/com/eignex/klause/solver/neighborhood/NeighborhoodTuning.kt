package com.eignex.klause.solver.neighborhood

// Every tuning constant of the exact neighborhoods and joint repair, in one place so that each can be read against the
// others.

// Companion searches: the work of one slice.
internal const val COMPANION_SLICE_WORK: Long = 5_000L

// Neighborhood selection of joint repair.
internal const val REPAIR_MAX_FREE_INTEGERS: Int = 32
internal const val REPAIR_MAX_SELECTION_VISITS: Int = 8192
internal const val REPAIR_MAX_INDEX_ENTRIES: Int = 1_048_576

// Exact joint repair: the slice of one query, and the refuted neighborhoods it remembers.
internal const val REPAIR_QUERY_SLICE_MILLIS: Long = 10L
internal const val REPAIR_QUERY_SLICE_WORK: Long = 64L
internal const val REPAIR_MAX_REFUTED_CONDITIONS: Int = 4
internal const val REPAIR_MAX_REFUTATION_ENTRIES: Int = 4096
internal const val REPAIR_MAX_REFUTATION_SCALAR_BITS: Int = 4096
internal const val REPAIR_MAX_REFUTATION_BYTES: Long = 1_048_576L

// Numerical joint repair. A dive may take a node per integer and Boolean plus the slack, within the
// minimum and maximum.
internal const val REPAIR_DIVE_MIN_NODES: Int = 256
internal const val REPAIR_DIVE_MAX_NODES: Int = 1024
internal const val REPAIR_DIVE_NODE_SLACK: Int = 64
internal const val REPAIR_DIVE_MAX_BACKTRACKS: Int = 16
internal const val REPAIR_MAX_STALLED_CAPTURES: Int = 4

// Diagnostic record of joint repair.
internal const val REPAIR_OBSERVATION_MAX_RECORDS: Int = 64
internal const val REPAIR_OBSERVATION_MAX_ENTRIES: Int = 16_384
internal const val REPAIR_OBSERVATION_MAX_BYTES: Long = 1_048_576L
internal const val REPAIR_OBSERVATION_MAX_SCALAR_BITS: Int = 4096
