package com.eignex.klause.bnb

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.simplexDualTolerance
import com.eignex.klause.util.UNIT_ROUNDOFF
import kotlin.math.abs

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

// Binary64 rounding allowance for `cutoff - constant - lowerBound`: four units of roundoff cover converting
// a wide integer objective constant and the two subtractions (matching FloatEvidence), so reduced-cost
// fixing never over-tightens past the cutoff.
internal const val REDUCED_COST_GAP_ROUNDOFF_UNITS: Double = 4.0

internal fun reducedCostGapRoundingMargin(cutoff: Double, constant: Double, lowerBound: Double): Double =
    REDUCED_COST_GAP_ROUNDOFF_UNITS * UNIT_ROUNDOFF * (abs(cutoff) + abs(constant) + abs(lowerBound))

// Spatial point polish: the error at which a point is settled (~9 * UNIT_ROUNDOFF, binary64 precision floor) and
// central-difference slope width (~cbrt(UNIT_ROUNDOFF), balancing O(h²) truncation against O(u/h) rounding).
internal const val POLISH_SETTLED: Double = 1e-15
internal const val POLISH_SLOPE_WIDTH: Double = 1e-6

// Numerical minimum box width floor for spatial branching: 1e-3x feasibility tolerance, floored at 1e-12,
// scaled by box magnitude. Boxes at or below this width are not split further and become UnresolvedLeaf when
// no other splittable column remains.
internal const val SPATIAL_MIN_BOX_WIDTH_TOL_FACTOR: Double = 1e-3
internal const val SPATIAL_MIN_BOX_WIDTH_FLOOR: Double = 1e-12

internal fun spatialMinBoxWidthTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance * SPATIAL_MIN_BOX_WIDTH_TOL_FACTOR, SPATIAL_MIN_BOX_WIDTH_FLOOR)

// Strict-boundary interior margin for spatial point polish and strict-boundary nudging: follows feasibility
// tolerance with a 1e-9 floor so points on strict faces are still pushed strictly inside.
internal const val SPATIAL_STRICT_BOUNDARY_MARGIN_FLOOR: Double = 1e-9

internal fun spatialStrictBoundaryMargin(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance, SPATIAL_STRICT_BOUNDARY_MARGIN_FLOOR)

// Numerical nonlinear-operator violation tolerance floor: follows feasibility tolerance with a 1e-9 floor;
// violations within this scaled margin do not trigger a spatial split.
internal const val SPATIAL_VIOLATION_TOLERANCE_FLOOR: Double = 1e-9

internal fun spatialViolationTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance, SPATIAL_VIOLATION_TOLERANCE_FLOOR)

// Narrow-band centering width threshold: bounded real boxes narrower than this share of their magnitude are
// centered at their midpoint as an early primal candidate; wider boxes keep the LP primal coordinate.
internal const val SPATIAL_NARROW_BAND_TOL_FACTOR: Double = 4.0
internal const val SPATIAL_NARROW_BAND_FLOOR: Double = 1e-6

internal fun spatialNarrowBandTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance * SPATIAL_NARROW_BAND_TOL_FACTOR, SPATIAL_NARROW_BAND_FLOOR)

// Relative objective match margin for preferring a narrow-band centered candidate ahead of the raw LP point;
// larger differences defer the centered point until after the LP point is tested.
internal const val SPATIAL_CENTERED_OBJECTIVE_TOL: Double = 1e-12

// Numerical tangent-cut separation tolerance: tangent cuts with violation at or below this share of the cut's
// scale are skipped.
internal const val SPATIAL_TANGENT_VIOLATION_TOL_FACTOR: Double = 0.5
internal const val SPATIAL_TANGENT_VIOLATION_FLOOR: Double = 1e-8

internal fun spatialTangentViolationTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance * SPATIAL_TANGENT_VIOLATION_TOL_FACTOR, SPATIAL_TANGENT_VIOLATION_FLOOR)

// Outward widening floor around zero for float OBBT bounds, where a single binary64 ulp is too small to absorb
// dual rounding noise; larger bounds widen by one ulp outward.
internal const val SPATIAL_OBBT_ZERO_WIDENING: Double = 1e-12

// Cap on numerical FBBT bounds pushed to the node LP: base scale, multiplier over original finite bounds, and
// absolute ceiling; larger tightened bounds stay in the FBBT boxes without being sent to the LP.
internal const val SPATIAL_FBBT_LP_BOUND_BASE: Double = 1e10
internal const val SPATIAL_FBBT_LP_BOUND_SCALE: Double = 100.0
internal const val SPATIAL_FBBT_LP_BOUND_CAP: Double = 1e100

// Open-box spatial split selection: minimum clearance from a finite endpoint before adopting an LP coordinate,
// and clamp magnitude for the adopted pivot; points outside these fall back to a fixed finite split point.
internal const val SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN: Double = 1e-3
internal const val SPATIAL_OPEN_SPLIT_MAX_PIVOT: Double = 1e6

// Pseudocost branching: the least gain a side scores (fixed-node MIP A/B over 1e-8..1e-4, 3 seeds, tied
// verdicts, objectives and nodes); clamps smaller gains so a zero side does not collapse the product.
internal const val PSEUDOCOST_SCORE_FLOOR: Double = 1e-6

// Exact spatial propagation keeps a bound only when it moves by more than this share of its size
// (fixed-node MINLP/QFNRA A/B over 1e-6..1e-2, 2 seeds, tied verdicts and objectives); smaller moves are
// ignored without re-enqueuing, except when leaving zero or collapsing to a point or empty box.
internal const val SPATIAL_MIN_EXACT_IMPROVEMENT: Double = 1e-4

// Spatial point polish ends conjugate gradients early once relative gradient norm drops below this share
// (fixed-node MINLP/QFNRA A/B over 1e-10..1e-6, 2 seeds, tied verdicts and objectives).
internal const val POLISH_GRADIENT_DECREASE: Double = 1e-8

// Minimum relative objective improvement required for a projected objective-descent step in spatial point
// polish to be accepted (avoids accepting rounding-noise steps along flat manifolds).
internal const val POLISH_OBJECTIVE_IMPROVE_TOL: Double = 1e-9

// Armijo sufficient-decrease slope for damped backtracking Newton steps in spatial point polish (1/5 of
// `polishRequiredDecrease`, standard c1 = 0.1): when a full Newton step overshoots curved nonconvex constraints,
// a halved step `alpha` is accepted once the residual drops by at least `POLISH_DAMPED_DECREASE_FRACTION * alpha`.
internal const val POLISH_DAMPED_DECREASE_FRACTION: Double = 0.1

// Relative safety padding for incumbent-cutoff FBBT in numerical spatial B&B: widens `c^T x + d <= cutoff`
// outward by at least `max(feasibilityTolerance, SPATIAL_CUTOFF_FBBT_REL_MARGIN * max(1, |cutoff|))` so
// binary64 objective evaluation and row-propagation rounding never prune an improving or tolerance-optimal point.
internal const val SPATIAL_CUTOFF_FBBT_REL_MARGIN: Double = 1e-6

// Coarser bound-tightening threshold for the virtual objective-cutoff row in numerical FBBT so smooth
// optima where the cutoff hyperplane is tangent to a curve do not zig-zag in O(1/k) convergence loops.
internal const val SPATIAL_CUTOFF_FBBT_MIN_IMPROVEMENT: Double = 1e-3

// Minimum relative anchor separation between permanently promoted convex tangents on the same 1-argument
// operator, preventing near-parallel global rows from accumulating and degrading simplex conditioning.
internal const val SPATIAL_GLOBAL_TANGENT_MIN_ANCHOR_GAP: Double = 5e-2

internal fun spatialCutoffFbbtMargin(cutoff: Double, feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance, SPATIAL_CUTOFF_FBBT_REL_MARGIN * maxOf(1.0, abs(cutoff)))

// Violation threshold below which numerical spatial local search treats its live point as feasible and
// invokes source checking: follows `spatialViolationTolerance` directly.
internal fun spatialLsViolationTolerance(feasibilityTolerance: Double): Double =
    spatialViolationTolerance(feasibilityTolerance)

// Minimum relative improvement over the standing global checked incumbent required for a budgeted mixed-mode
// numerical LS arm to earn an additional work grant, preventing micro-noise steps from consuming B&B nodes.
internal const val SPATIAL_LS_GLOBAL_IMPROVE_REL_TOL: Double = 1e-4

// Floating-point comparison tolerance for numerical spatial local search violation scores and polish drops,
// avoiding noise-driven ties and degenerate zero-progress steps.
internal const val SPATIAL_LS_SCORE_TOL: Double = 1e-12

// Secondary objective tie-break weight applied during infeasible constraint repair in numerical spatial LS
// so moves with equal violation reduction prefer better objective direction.
internal const val SPATIAL_LS_OBJ_TIE_WEIGHT: Double = 1e-6

// Relative violation-drop margin required for a tabu move in numerical spatial LS to satisfy aspiration.
internal const val SPATIAL_LS_ASPIRATION_REL_MARGIN: Double = 1e-9

// Relative safety margin above the standing objective cutoff before numerical spatial LS skips a redundant
// source verification check on an estimated non-improving candidate.
internal const val SPATIAL_LS_CUTOFF_SKIP_REL_MARGIN: Double = 1e-9
