package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import kotlin.math.abs

// Float margins of spatial branch-and-bound, gathered in one file so they can be read against each other.

// Numerical minimum box width floor for spatial branching: 1e-3x feasibility tolerance, floored at 1e-12,
// scaled by box magnitude. Boxes at or below this width are not split further and become UnresolvedLeaf when
// no other splittable column remains.
@InternalKlauseApi
const val SPATIAL_MIN_BOX_WIDTH_TOL_FACTOR: Double = 1e-3

@InternalKlauseApi
const val SPATIAL_MIN_BOX_WIDTH_FLOOR: Double = 1e-12

@InternalKlauseApi
fun spatialMinBoxWidthTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance * SPATIAL_MIN_BOX_WIDTH_TOL_FACTOR, SPATIAL_MIN_BOX_WIDTH_FLOOR)

// Strict-boundary interior margin for spatial point polish and strict-boundary nudging: follows feasibility
// tolerance with a 1e-9 floor so points on strict faces are still pushed strictly inside.
@InternalKlauseApi
const val SPATIAL_STRICT_BOUNDARY_MARGIN_FLOOR: Double = 1e-9

@InternalKlauseApi
fun spatialStrictBoundaryMargin(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance, SPATIAL_STRICT_BOUNDARY_MARGIN_FLOOR)

// Numerical nonlinear-operator violation tolerance floor: follows feasibility tolerance with a 1e-9 floor;
// violations within this scaled margin do not trigger a spatial split.
@InternalKlauseApi
const val SPATIAL_VIOLATION_TOLERANCE_FLOOR: Double = 1e-9

@InternalKlauseApi
fun spatialViolationTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance, SPATIAL_VIOLATION_TOLERANCE_FLOOR)

// Narrow-band centering width threshold: bounded real boxes narrower than this share of their magnitude are
// centered at their midpoint as an early primal candidate; wider boxes keep the LP primal coordinate.
@InternalKlauseApi
const val SPATIAL_NARROW_BAND_TOL_FACTOR: Double = 4.0

@InternalKlauseApi
const val SPATIAL_NARROW_BAND_FLOOR: Double = 1e-6

@InternalKlauseApi
fun spatialNarrowBandTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance * SPATIAL_NARROW_BAND_TOL_FACTOR, SPATIAL_NARROW_BAND_FLOOR)

// Relative objective match margin for preferring a narrow-band centered candidate ahead of the raw LP point;
// larger differences defer the centered point until after the LP point is tested.
@InternalKlauseApi
const val SPATIAL_CENTERED_OBJECTIVE_TOL: Double = 1e-12

// Numerical tangent-cut separation tolerance: tangent cuts with violation at or below this share of the cut's
// scale are skipped.
@InternalKlauseApi
const val SPATIAL_TANGENT_VIOLATION_TOL_FACTOR: Double = 0.5

@InternalKlauseApi
const val SPATIAL_TANGENT_VIOLATION_FLOOR: Double = 1e-8

@InternalKlauseApi
fun spatialTangentViolationTolerance(feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance * SPATIAL_TANGENT_VIOLATION_TOL_FACTOR, SPATIAL_TANGENT_VIOLATION_FLOOR)

// Outward widening floor around zero for float OBBT bounds, where a single binary64 ulp is too small to absorb
// dual rounding noise; larger bounds widen by one ulp outward.
@InternalKlauseApi
const val SPATIAL_OBBT_ZERO_WIDENING: Double = 1e-12

// Cap on numerical FBBT bounds pushed to the node LP: base scale, multiplier over original finite bounds, and
// absolute ceiling; larger tightened bounds stay in the FBBT boxes without being sent to the LP.
@InternalKlauseApi
const val SPATIAL_FBBT_LP_BOUND_BASE: Double = 1e10

@InternalKlauseApi
const val SPATIAL_FBBT_LP_BOUND_SCALE: Double = 100.0

@InternalKlauseApi
const val SPATIAL_FBBT_LP_BOUND_CAP: Double = 1e100

// Open-box spatial split selection: minimum clearance from a finite endpoint before adopting an LP coordinate,
// and clamp magnitude for the adopted pivot; points outside these fall back to a fixed finite split point.
@InternalKlauseApi
const val SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN: Double = 1e-3

@InternalKlauseApi
const val SPATIAL_OPEN_SPLIT_MAX_PIVOT: Double = 1e6

// Exact spatial propagation keeps a bound only when it moves by more than this share of its size
// (fixed-node MINLP/QFNRA A/B over 1e-6..1e-2, 2 seeds, tied verdicts and objectives); smaller moves are
// ignored without re-enqueuing, except when leaving zero or collapsing to a point or empty box.
@InternalKlauseApi
const val SPATIAL_MIN_EXACT_IMPROVEMENT: Double = 1e-4

// Relative safety padding for incumbent-cutoff FBBT in numerical spatial B&B: widens `c^T x + d <= cutoff`
// outward by at least `max(feasibilityTolerance, SPATIAL_CUTOFF_FBBT_REL_MARGIN * max(1, |cutoff|))` so
// binary64 objective evaluation and row-propagation rounding never prune an improving or tolerance-optimal point.
@InternalKlauseApi
const val SPATIAL_CUTOFF_FBBT_REL_MARGIN: Double = 1e-6

// Coarser bound-tightening threshold for the virtual objective-cutoff row in numerical FBBT so smooth
// optima where the cutoff hyperplane is tangent to a curve do not zig-zag in O(1/k) convergence loops.
@InternalKlauseApi
const val SPATIAL_CUTOFF_FBBT_MIN_IMPROVEMENT: Double = 1e-3

// Minimum relative anchor separation between permanently promoted convex tangents on the same 1-argument
// operator, preventing near-parallel global rows from accumulating and degrading simplex conditioning.
@InternalKlauseApi
const val SPATIAL_GLOBAL_TANGENT_MIN_ANCHOR_GAP: Double = 5e-2

@InternalKlauseApi
fun spatialCutoffFbbtMargin(cutoff: Double, feasibilityTolerance: Double): Double =
    maxOf(feasibilityTolerance, SPATIAL_CUTOFF_FBBT_REL_MARGIN * maxOf(1.0, abs(cutoff)))
