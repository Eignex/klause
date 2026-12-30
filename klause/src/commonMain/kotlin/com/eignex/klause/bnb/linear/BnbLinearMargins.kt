package com.eignex.klause.bnb.linear

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE

// Every float margin of the linear branch and bound, in one place so that each can be read against the others and
// against the tolerances of the LP engine underneath.

// A guarded row is violated at an LP point when its activity exceeds the bound by more than the LP engine's primal
// feasibility tolerance times the row's scale.
internal fun guardedRowTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Relative distance within which a binary64 ray rate reads as a fraction, and the share of the largest rate under which
// it reads as zero. Two fractions with denominators up to 1e5 lie at least 1e-10 apart, so no other fraction that small
// is this close, and the distance stays far above the few ulps that a basis solve leaves on a rate.
internal const val RAY_RATE_TOL: Double = 1e-10

// Magnitude window outside which `NumericalLinearModel` rescales an emitted source row by an exact power of two
// before handing it to the numerical LP and FBBT. Exact binary64 denominator clearing inflates decimal rows by
// 2^50..2^54 (~1e15..1.8e16), which overwhelms unit slacks in unscaled LP fallbacks; keeping coefficients within
// `[1e-9, 1e9]` leaves ordinary integral rows untouched while staying well inside binary64 precision above the
// 1e-7 feasibility tolerance.
internal const val SOURCE_ROW_NORMALIZE_MIN_COEFF: Double = 1e-9
internal const val SOURCE_ROW_NORMALIZE_MAX_COEFF: Double = 1e9
