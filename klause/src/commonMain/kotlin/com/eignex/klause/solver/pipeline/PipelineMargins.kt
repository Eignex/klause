package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE

// Every float margin of the solve pipeline, in one place so that each can be read against the others and against the
// tolerances of the LP engine underneath. Integrality checks in joint repair and nonlinear BnB use
// `lpIntegralityTolerance` from `lp.engine` directly.

// A guarded row is violated at an LP point when its activity exceeds the bound by more than the LP engine's primal
// feasibility tolerance times the row's scale.
internal fun guardedRowTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Relative slack between a local-search arm's claimed objective and the exact one when continuous terms weigh in:
// 10x the LP feasibility tolerance (matches `objectiveClaimTolerance` in witness validation).
internal fun openObjectiveTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Relative distance within which a binary64 ray rate reads as a fraction, and the share of the largest rate under which
// it reads as zero. Two fractions with denominators up to 1e5 lie at least 1e-10 apart, so no other fraction that small
// is this close, and the distance stays far above the few ulps that a basis solve leaves on a rate.
internal const val RAY_RATE_TOL: Double = 1e-10
