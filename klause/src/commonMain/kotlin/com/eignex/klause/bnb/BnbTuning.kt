package com.eignex.klause.bnb

// Every tuning constant of the branch-and-bound engine and its spatial search that is not a float margin, in
// one place so that each can be read against the others. The float margins are in `BnbMargins.kt`.

// Root cut rounds.
internal const val DEFAULT_ROOT_CUT_ROUNDS: Int = 6
internal const val AGGRESSIVE_ROOT_CUT_ROUNDS: Int = 10
internal const val MAX_ROOT_CUTS_PER_ROUND: Int = 24
internal const val MAX_ROOT_CUTS: Int = 128
internal const val ROOT_CUT_WORK_LIMIT: Long = 2_000_000L
internal const val ROOT_CUT_ROUND_WORK_LIMIT: Long = 400_000L
internal const val ROOT_CUT_SLICE_FRACTION: Double = 0.4

// Fractional LP points between two rounding dives below the top of the tree.
internal const val ROUNDING_HEURISTIC_CADENCE: Long = 8L

// Gain per unit of fraction assumed while no branching has been observed.
internal const val DEFAULT_PSEUDOCOST: Double = 1.0

// Retired rows at which the node LP is compacted.
internal const val NODE_LP_COMPACT_RETIRED_ROWS: Int = 32

// Bits of the widest exact number the spatial search puts in the LP.
internal const val SPATIAL_MAX_LP_BITS: Int = 4096

// Spatial propagation steps per run, in numerical and in exact mode.
internal const val SPATIAL_MAX_PROPAGATION_STEPS: Int = 4096
internal const val SPATIAL_MAX_EXACT_PROPAGATION_STEPS: Int = 128

// Spatial point polish: the Newton rounds, the descent iterations of one round, the share of the error a round
// may leave, the initial buffer sizes and the row entries that cost one unit of work.
internal const val POLISH_MAX_ROUNDS: Int = 12
internal const val POLISH_MAX_ITERATIONS: Int = 200
internal const val POLISH_REQUIRED_DECREASE: Double = 0.5
internal const val POLISH_INITIAL_ENTRIES: Int = 32
internal const val POLISH_INITIAL_ROWS: Int = 16
internal const val POLISH_ENTRIES_PER_CHARGE: Int = 16
