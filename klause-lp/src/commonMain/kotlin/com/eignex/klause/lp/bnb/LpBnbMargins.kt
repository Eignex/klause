package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.simplexDualTolerance
import com.eignex.klause.util.UNIT_ROUNDOFF
import kotlin.math.abs

// Float margins of the LP-backed branch-and-bound layer, kept together so each can be read against
// the tolerances of the LP engine underneath. Integrality checks use `lpIntegralityTolerance` from
// `lp.engine` directly.

// Bound pruning slack in numerical mode: follows the LP engine's primal feasibility tolerance.
@InternalKlauseApi
fun bnbBoundPruningTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Objective-closure slack when a verified integral point matches the node's LP relaxation bound in numerical
// mode (10x LP feasibility tolerance; kept separate from integrality tolerance).
@InternalKlauseApi
fun bnbObjectiveClosureTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Reduced-cost fixing: reduced costs within the first (simplex dual tolerance) are zero, and the second
// (LP integrality tolerance) widens the move a reduced cost allows before it is rounded down.
@InternalKlauseApi
fun reducedCostFixingTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    simplexDualTolerance(feasibilityTolerance)

@InternalKlauseApi
fun reducedCostFixingSafety(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    lpIntegralityTolerance(feasibilityTolerance)

// Binary64 rounding allowance for `cutoff - constant - lowerBound`: four units of roundoff cover converting
// a wide integer objective constant and the two subtractions (matching FloatEvidence), so reduced-cost
// fixing never over-tightens past the cutoff.
@InternalKlauseApi
const val REDUCED_COST_GAP_ROUNDOFF_UNITS: Double = 4.0

@InternalKlauseApi
fun reducedCostGapRoundingMargin(cutoff: Double, constant: Double, lowerBound: Double): Double =
    REDUCED_COST_GAP_ROUNDOFF_UNITS * UNIT_ROUNDOFF * (abs(cutoff) + abs(constant) + abs(lowerBound))

// Derives a B&B configuration's integrality and bound-pruning tolerances from the LP feasibility tolerance.
@InternalKlauseApi
fun BnbConfig.withLpTolerances(
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    numericalMode: Boolean = true,
): BnbConfig = copy(
    integralityTolerance = lpIntegralityTolerance(feasibilityTolerance),
    boundPruningTolerance = if (numericalMode) bnbBoundPruningTolerance(feasibilityTolerance) else 0.0,
)
