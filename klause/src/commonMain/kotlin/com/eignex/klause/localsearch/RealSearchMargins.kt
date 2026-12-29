package com.eignex.klause.localsearch

// Every float margin of the real-variable moves of local search, in one place so that each can be read
// against the others. All are relative to the size of the values they compare.

// Relative remainder at which a computed real counts as met (~90 * UNIT_ROUNDOFF, binary64 Newton floor).
internal const val REAL_EQUATION_SETTLED: Double = 1e-14

// Relative size below which a difference of two weights is binary64 cancellation noise (~1e4 * UNIT_ROUNDOFF).
internal const val REAL_WEIGHT_CANCELLED: Double = 1e-12

// Shares of the largest weight in a row that a pivot, a result and a resolved real must reach: fixed-node LS
// A/B on real MiniZinc models (pivot 1e-3..1e-1, result 1e-8..1e-4, resolve 1e-4..1e-2, 3 seeds) tied verdicts,
// objectives and nodes across all arms.
internal const val REAL_PIVOT_WEIGHT: Double = 1e-2
internal const val REAL_RESULT_WEIGHT: Double = 1e-6
internal const val REAL_RESOLVE_WEIGHT: Double = 1e-3

// Shortest step of a move, as a share of the smaller of the span and the scale: fixed-node LS A/B on real
// MiniZinc models (1e-10..1e-6, 3 seeds) tied verdicts, objectives and nodes across all arms.
internal const val REAL_SHORTEST_STEP: Double = 1e-8

// Binary64 cancellation and rounding guards (~1e4 * UNIT_ROUNDOFF): blocked step share, parallel-line rate,
// and bound overshoot snapped back onto the bound.
internal const val REAL_STEP_BLOCKED: Double = 1e-12
internal const val REAL_RATE_PARALLEL: Double = 1e-12
internal const val REAL_BOUND_ROUNDING: Double = 1e-12

// Continuous polish Newton projection and active-constraint nullspace objective descent margins:
// settled error (~9 * UNIT_ROUNDOFF, binary64 precision floor), fallback central-difference width
// (~cbrt(UNIT_ROUNDOFF)), CG relative gradient exit, Armijo damped decrease slope, minimum relative
// objective drop along flat manifolds, and strict-inequality / feasibility floors.
internal const val REAL_POLISH_SETTLED: Double = 1e-15
internal const val REAL_POLISH_SLOPE_WIDTH: Double = 1e-6
internal const val REAL_POLISH_GRADIENT_DECREASE: Double = 1e-8
internal const val REAL_POLISH_DAMPED_DECREASE_FRACTION: Double = 0.1
internal const val REAL_POLISH_OBJECTIVE_IMPROVE_TOL: Double = 1e-9
internal const val REAL_POLISH_STRICT_MARGIN_FLOOR: Double = 1e-9
internal const val REAL_POLISH_FEASIBLE_ERROR_FLOOR: Double = 1e-9
