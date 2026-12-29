package com.eignex.klause.lp.relaxation

import com.eignex.klause.lp.engine.MIN_SIMPLEX_TOLERANCE
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import kotlin.math.abs
import kotlin.math.ulp

// Every float margin of LP relaxation, in one place so that each can be read against the others and against the
// tolerances of the LP engine they follow.

// Binary64 ULP steps used to pull active non-equality sides inward when re-solving a refused numerical leaf optimum
// whose rational tolerance bounds rounded outward in binary64.
internal const val LEAF_INWARD_ULP_STEPS: Int = 8

// Caps each side's inward shift of a finite range [lo, hi] so two-sided bands keep at least half their width.
internal const val LEAF_INWARD_RANGE_CAP_FRACTION: Double = 0.25

// Tighter simplex feasibility tolerance when re-solving a numerical leaf LP whose first float optimum was refused or
// only passed via scaled-row slack (for example, when a fixed big-M column widened a row's scaling or boundary drift
// pushed a residual past the declared tolerance): 1/100 of the solve's tolerance, floored at `MIN_SIMPLEX_TOLERANCE`
// (1e-9), keeps the retried primal point two orders of magnitude inside the source tolerance while staying above
// binary64 basis drift.
internal fun leafRetryFeasibilityTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    (0.01 * feasibilityTolerance).coerceIn(MIN_SIMPLEX_TOLERANCE, feasibilityTolerance)

// Distance within which a non-equality side is treated as binding at the refused leaf primal point: twice the retry
// simplex feasibility tolerance covers any active face without catching the opposite face of a wider source band.
internal fun leafInwardActiveTolerance(tightTolerance: Double, magnitude: Double): Double =
    maxOf(2.0 * tightTolerance, LEAF_INWARD_ULP_STEPS * magnitude.ulp)

// Inward shift for an active variable bound during refused leaf recovery: ULP steps alone on the first pass, then
// twice the retry simplex tolerance (capped to a quarter of the solve's feasibility tolerance) if simplex drift
// kept the point outside the source band.
internal fun leafInwardBoundMargin(
    tightTolerance: Double,
    feasibilityTolerance: Double,
    bound: Double,
    toleranceStep: Boolean,
): Double {
    val ulpShift = if (bound == 0.0) 0.0 else LEAF_INWARD_ULP_STEPS * abs(bound).ulp
    if (!toleranceStep) return ulpShift
    return maxOf(ulpShift, minOf(LEAF_INWARD_RANGE_CAP_FRACTION * feasibilityTolerance, 2.0 * tightTolerance))
}

// Inward shift for an active inequality row side during refused leaf recovery, scaling the ULP term with row arity
// and evaluated activity magnitude.
internal fun leafInwardRowMargin(
    tightTolerance: Double,
    feasibilityTolerance: Double,
    magnitude: Double,
    terms: Int,
    toleranceStep: Boolean,
): Double {
    val ulpShift = LEAF_INWARD_ULP_STEPS * maxOf(1, terms) * magnitude.ulp
    if (!toleranceStep) return ulpShift
    return maxOf(ulpShift, minOf(LEAF_INWARD_RANGE_CAP_FRACTION * feasibilityTolerance, 2.0 * tightTolerance))
}

// Maximum minimized objective increase over the unshifted leaf optimum allowed to certify an inward-recovered point
// as a tolerance optimum; a larger increase stays a feasible witness without claiming leaf optimality.
internal fun leafInwardOptimumLossTolerance(
    feasibilityTolerance: Double,
    tightTolerance: Double,
    objective: Double,
): Double = minOf(feasibilityTolerance, 10.0 * tightTolerance) * maxOf(1.0, abs(objective))
