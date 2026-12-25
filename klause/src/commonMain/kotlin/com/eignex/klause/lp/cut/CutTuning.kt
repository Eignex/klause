package com.eignex.klause.lp.cut

// Every tuning constant of cut separation and the cut pool that is not a float margin, in one place so that each can
// be read against the others. The float margins are in `CutMargins.kt`.

// Cut pool. Exceeding CUT_POOL_MAX_CUTS declines or evicts lowest-activity cuts; exceeding preparation units skips
// layout/source caching and remaps uncached; cuts nearly parallel below orthogonality are skipped during selection;
// cuts slack for CUT_POOL_MAX_CONSECUTIVE_INACTIVE observations are retired (re-separable later).
internal const val CUT_POOL_MAX_CUTS: Int = 2048
internal const val CUT_POOL_MAX_PREPARATION_UNITS: Long = 262_144L
internal const val CUT_POOL_MIN_ORTHOGONALITY: Double = 0.05
internal const val CUT_ACTIVITY_DECAY: Double = 0.8
internal const val CUT_POOL_MAX_CONSECUTIVE_INACTIVE: Int = 100

// Aggregation MIR. The row cap bounds the `O(rows²)` pair sweep (extra rows are not aggregated); the cut cap ends
// emission for this round (later rounds can separate more).
internal const val MAX_AGGREGATION_ROWS: Int = 48
internal const val MAX_AGGREGATION_CUTS: Int = 16

// Separators over global constraints: exceeding value/variable caps skips that cut family (CP stays complete);
// exceeding MAX_CIRCUIT_CUTS ends subtour emission for this round.
internal const val MAX_ASSIGNMENT_VALUES: Int = 512
internal const val MAX_CIRCUIT_CUTS: Int = 64
internal const val MAX_GCC_VARS: Int = 4096
internal const val MAX_GCC_VALUES: Int = 512

// Variables probed when building the cached implication graph; unprobed variables yield no implied-bound cuts.
internal const val MAX_IMPLIED_BOUND_CANDIDATES: Int = 512

// Largest knapsack capacity the lifting DP of a cover runs on; larger covers emit unlifted minimal cover cuts.
internal const val MAX_COVER_LIFT_CAPACITY: Long = 4096L

// Per-call work limit and work-flush batch for clique and scheduling-completion separators; exceeding stops the
// separator for this round and returns cuts found so far.
internal const val SEPARATOR_WORK_LIMIT: Long = 1_000_000L
internal const val SEPARATOR_POLL_BATCH: Long = 256L

// Model cuts: separation and selection. Near-parallel cuts above cosine are skipped; rows wider than max row width
// are skipped; exceeding row, pair, divisor, candidate, cut, or work caps stops that loop for the current call and
// returns cuts found so far.
internal const val MODEL_CUT_MAX_COSINE: Double = 0.95
internal const val MODEL_CUT_MAX_MIR_ROWS: Int = 512
internal const val MODEL_CUT_MAX_ROW_WIDTH: Int = 128
internal const val MODEL_CUT_MAX_PAIR_ROWS: Int = 64
internal const val MODEL_CUT_MAX_DIVISORS_PER_ROW: Int = 4
internal const val MODEL_CUT_MAX_CANDIDATES: Int = 64
internal const val MODEL_CUT_MAX_CUTS: Int = 16
internal const val MODEL_CUT_WORK_LIMIT: Long = 250_000L

// Model cuts: rows or intermediates exceeding integer coefficient, RHS, or exact bit-width caps skip that cut
// candidate while keeping the base relaxation sound.
internal const val MODEL_CUT_MAX_INT_COEFF: Long = 1_000_000_000L
internal const val MODEL_CUT_MAX_INT_RHS: Long = 1_000_000_000_000L
internal const val MODEL_CUT_MAX_EXACT_BITS: Int = 128

// Root cut rounds: per-round cut and work caps end one round; total rounds, total cuts, and total work caps finish
// root cut harvesting and proceed to search.
internal const val DEFAULT_ROOT_CUT_ROUNDS: Int = 6
internal const val MAX_ROOT_CUTS_PER_ROUND: Int = 24
internal const val MAX_ROOT_CUTS: Int = 128
internal const val ROOT_CUT_WORK_LIMIT: Long = 2_000_000L
internal const val ROOT_CUT_ROUND_WORK_LIMIT: Long = 400_000L
