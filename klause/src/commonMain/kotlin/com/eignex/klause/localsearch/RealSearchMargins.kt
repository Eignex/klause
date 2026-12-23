package com.eignex.klause.localsearch

// Every float margin of the real-variable moves of local search, in one place so that each can be read
// against the others. All are relative to the size of the values they compare.

// Relative remainder at which a computed real counts as met.
internal const val REAL_EQUATION_SETTLED: Double = 1e-14

// Relative size below which a difference of two weights is rounding.
internal const val REAL_WEIGHT_CANCELLED: Double = 1e-12

// Shares of the largest weight in a row that a pivot, a result and a resolved real must reach.
internal const val REAL_PIVOT_WEIGHT: Double = 1e-2
internal const val REAL_RESULT_WEIGHT: Double = 1e-6
internal const val REAL_RESOLVE_WEIGHT: Double = 1e-3

// Shortest step of a move, as a share of the smaller of the span and the scale.
internal const val REAL_SHORTEST_STEP: Double = 1e-8

// Share of an ordinary step below which a line goes nowhere.
internal const val REAL_STEP_BLOCKED: Double = 1e-12

// Relative size below which a rate is rounding and the line runs parallel to a limit.
internal const val REAL_RATE_PARALLEL: Double = 1e-12

// Relative overshoot of a bound that is rounding and snaps back to the bound.
internal const val REAL_BOUND_ROUNDING: Double = 1e-12
