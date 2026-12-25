package com.eignex.klause.localsearch

// Fixed binary64 rounding and cancellation guards of real-variable moves in local search.
// All are relative to the size of the values they compare. Heuristic pivot/step shares live on LocalSearchTuning.

// Relative remainder at which a computed real counts as met (~90 * UNIT_ROUNDOFF, binary64 Newton floor).
internal const val REAL_EQUATION_SETTLED: Double = 1e-14

// Relative size below which a difference of two weights is binary64 cancellation noise (~1e4 * UNIT_ROUNDOFF).
internal const val REAL_WEIGHT_CANCELLED: Double = 1e-12

// Binary64 cancellation and rounding guards (~1e4 * UNIT_ROUNDOFF): blocked step share, parallel-line rate,
// and bound overshoot snapped back onto the bound.
internal const val REAL_STEP_BLOCKED: Double = 1e-12
internal const val REAL_RATE_PARALLEL: Double = 1e-12
internal const val REAL_BOUND_ROUNDING: Double = 1e-12
