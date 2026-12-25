package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.simplexDualTolerance

// Every float margin of the branch-and-bound engine and its spatial search, in one place so that each can
// be read against the others and against the tolerances of the LP engine underneath. Integrality checks use
// `lpIntegralityTolerance` from `lp.engine` directly.

// A row holds at an LP point when its activity is within this of the bound, relative to the row's scale:
// follows the LP engine's primal feasibility tolerance.
internal fun bnbRowTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Bound pruning slack in numerical mode: follows the LP engine's primal feasibility tolerance.
internal fun bnbBoundPruningTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Objective-closure slack when a verified integral point matches the node's LP relaxation bound in numerical
// mode (10x LP feasibility tolerance; kept separate from integrality tolerance).
internal fun bnbObjectiveClosureTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Reduced-cost fixing: reduced costs within the first (simplex dual tolerance) are zero, and the second
// (LP integrality tolerance) widens the move a reduced cost allows before it is rounded down.
internal fun reducedCostFixingTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    simplexDualTolerance(feasibilityTolerance)

internal fun reducedCostFixingSafety(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    lpIntegralityTolerance(feasibilityTolerance)

// Spatial point polish: the error at which a point is settled (~9 * UNIT_ROUNDOFF, binary64 precision floor) and
// central-difference slope width (~cbrt(UNIT_ROUNDOFF), balancing O(h²) truncation against O(u/h) rounding).
internal const val POLISH_SETTLED: Double = 1e-15
internal const val POLISH_SLOPE_WIDTH: Double = 1e-6
