package com.eignex.klause.lp.cut

// Every tuning constant of cut separation and the cut pool that is not a float margin, in one place so that each can
// be read against the others. The float margins are in `CutMargins.kt`.

// Cut pool. The size bounds the per-node LP cost of a pathological root over-harvest; a normal harvest stays well
// below.
internal const val CUT_POOL_MAX_CUTS: Int = 2048
internal const val CUT_POOL_MAX_PREPARATION_UNITS: Long = 262_144L
internal const val CUT_POOL_MIN_ORTHOGONALITY: Double = 0.05
internal const val CUT_ACTIVITY_DECAY: Double = 0.8
internal const val CUT_POOL_MAX_CONSECUTIVE_INACTIVE: Int = 100

// Aggregation MIR. The row cap bounds the `O(rows²)` pair sweep.
internal const val MAX_AGGREGATION_ROWS: Int = 48
internal const val MAX_AGGREGATION_CUTS: Int = 16

// Separators over global constraints.
internal const val MAX_ASSIGNMENT_VALUES: Int = 512
internal const val MAX_CIRCUIT_CUTS: Int = 64
internal const val MAX_GCC_VARS: Int = 4096
internal const val MAX_GCC_VALUES: Int = 512

internal const val MAX_IMPLIED_BOUND_CANDIDATES: Int = 512

// Largest knapsack capacity the lifting DP of a cover runs on.
internal const val MAX_COVER_LIFT_CAPACITY: Long = 4096L

// Model cuts: separation and selection.
internal const val MODEL_CUT_MAX_COSINE: Double = 0.95
internal const val MODEL_CUT_MAX_MIR_ROWS: Int = 512
internal const val MODEL_CUT_MAX_PAIR_ROWS: Int = 64
internal const val MODEL_CUT_MAX_CANDIDATES: Int = 64
internal const val MODEL_CUT_MAX_CUTS: Int = 16
internal const val MODEL_CUT_WORK_LIMIT: Long = 250_000L

// Model cuts: the size of integer rows and of exact coefficients.
internal const val MODEL_CUT_MAX_INT_COEFF: Long = 1_000_000_000L
internal const val MODEL_CUT_MAX_INT_RHS: Long = 1_000_000_000_000L
internal const val MODEL_CUT_MAX_EXACT_BITS: Int = 128

// Root cut rounds.
internal const val DEFAULT_ROOT_CUT_ROUNDS: Int = 6
internal const val MAX_ROOT_CUTS_PER_ROUND: Int = 24
internal const val MAX_ROOT_CUTS: Int = 128
internal const val ROOT_CUT_WORK_LIMIT: Long = 2_000_000L
internal const val ROOT_CUT_ROUND_WORK_LIMIT: Long = 400_000L
