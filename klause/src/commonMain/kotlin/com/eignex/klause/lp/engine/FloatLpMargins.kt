package com.eignex.klause.lp.engine

// Every float margin of the LP engine, in one place so that each can be read against the others. A margin
// below the simplex tolerances trusts the engine further than the engine promises; one above them discards
// evidence the engine did establish.

// Default simplex tolerances, matching the numerical source default feasibility slack (1e-7). Exact-mode
// solves run the float simplex at this default for guidance and certify every claim in exact arithmetic.
internal const val SIMPLEX_FEASIBILITY_TOLERANCE: Double = 1e-7
internal const val SIMPLEX_TOLERANCE: Double = SIMPLEX_FEASIBILITY_TOLERANCE

// Bounds within which a solve's source feasibility tolerance drives the binary64 simplex: below 1e-9 basis
// update drift prevents convergence; above 1e-4 pivot zeroing and 10x integrality noise grow unsafe.
internal const val MIN_SIMPLEX_TOLERANCE: Double = 1e-9
internal const val MAX_SIMPLEX_TOLERANCE: Double = 1e-4

// Maps a solve's source feasibility tolerance to the simplex's working primal feasibility tolerance.
internal fun simplexToleranceFor(sourceTolerance: Double): Double =
    if (sourceTolerance.isFinite() && sourceTolerance > 0.0) {
        sourceTolerance.coerceIn(MIN_SIMPLEX_TOLERANCE, MAX_SIMPLEX_TOLERANCE)
    } else {
        SIMPLEX_FEASIBILITY_TOLERANCE
    }

// Dual pricing, zero-rate and pivot-floor tolerance: follows the simplex feasibility tolerance.
internal fun simplexDualTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Dual-simplex tiny-violation refactorization check: retry once on a fresh basis when an apparent
// infeasibility lies within one order of magnitude of the simplex feasibility tolerance.
internal fun simplexRecoveryViolationLimit(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Theory pricing zero-support floor and minimum pivot magnitude: derived from the simplex tolerance.
internal fun theorySupportTolerance(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = simplexTolerance
internal fun theoryPivotMagnitudeFloor(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = 10.0 * simplexTolerance

// Pivot acceptance, shared by the primal phases, the dual phase and dual reduced-cost pricing:
// relative discrepancy between row and spike pivot elements follows the simplex tolerance; single-update
// rounding margin is ~90 * UNIT_ROUNDOFF (binary64 arithmetic); carried-state drift allowance follows 10x
// simplex tolerance because optimality, infeasibility and refactorization always refresh from scratch;
// Harris two-pass ratio slack is half the simplex tolerance so a pivot never exceeds the feasibility bound.
internal fun pivotRelativeError(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = simplexTolerance
internal const val ROUNDING_MARGIN: Double = 1.0e-14
internal fun carriedStateDriftAllowance(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double =
    10.0 * simplexTolerance
internal fun simplexHarrisTolerance(tolerance: Double = SIMPLEX_TOLERANCE): Double = 0.5 * tolerance

// Minimum relative pivot ratio in triangular crash basis construction: fixed-node MIP/LP A/B over 1e-9..1e-4
// tied verdicts and objectives with 1e-7 giving the lowest total LP work.
internal const val DEFAULT_MIN_CRASH_PIVOT_RATIO: Double = 1e-7

// Smallest dual steepest-edge weight; an update below it, or not finite, takes this value: fixed-node MIP/LP A/B
// over 1e-6..1e-2 tied verdicts and objectives with 1e-4 giving the lowest total LP work.
internal const val DEFAULT_DSE_MIN_WEIGHT: Double = 1e-4

// Cost perturbation: base relative scale and max heal ratio (fixed-node continuous-MIP/LP A/B sweeping 0.1x..10x
// scale and 1e-4..1e-2 heal ratio tied verdicts and objectives with 1e-5 / 1e-3 giving the lowest LP work); the
// absolute floor follows the simplex tolerance (20x) so perturbation always exceeds pricing tolerance.
internal const val DEFAULT_PERTURBATION_BASE_SCALE: Double = 1e-5
internal fun perturbationMinFloor(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = 20.0 * simplexTolerance
internal const val DEFAULT_PERTURBATION_MAX_HEAL_RATIO: Double = 1e-3

// One LP integrality tolerance shared across engines (simplex tableau cuts, branch and bound, cut separation,
// backtracking guidance, numerical repair, nonlinear branching, RINS): 10x simplex feasibility tolerance so
// simplex primal feasibility error is never mistaken for fractionality.
internal fun lpIntegralityTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Float evidence: tolerance under which numerical dual feasibility and Farkas refutations are read; follows
// the simplex feasibility tolerance. A reduced cost summed from k terms carries at most `(k + 4)·u·Σ|terms|`.
internal fun floatEvidenceTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Duals from a float basis solve carry binary64 conditioning residual (~1e4 * UNIT_ROUNDOFF) beyond summation
// rounding. Purely relative, so a column priced only by tiny terms keeps a tiny margin; capped by tolerance.
internal const val DUAL_NOISE: Double = 1e-12

// Binary64 noise floors for normalized Farkas rays: multipliers below RAY_NOISE (~1e4 * UNIT_ROUNDOFF) are
// dropped, and ratios within WHOLE_MULTIPLE_TOLERANCE (~1e7 * UNIT_ROUNDOFF) snap to whole candidates (always
// re-checked by farkasSign).
internal const val RAY_NOISE: Double = 1e-12
internal const val WHOLE_MULTIPLE_TOLERANCE: Double = 1e-9

// Slack below a numerical bound before integral rounding: absolute slack follows lpIntegralityTolerance,
// relative slack follows 0.01x feasibility tolerance so float noise is never rounded up an integer step.
internal fun integralObjectiveSlack(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    lpIntegralityTolerance(feasibilityTolerance)

internal fun integralObjectiveRelativeSlack(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    0.01 * feasibilityTolerance

// Duals this far below the largest (~9 * UNIT_ROUNDOFF) carry no information a binary64 basis solve resolves.
internal const val NEGLIGIBLE_DUAL: Double = 1e-15

// Per-row contribution ceiling below which a BTRAN entry in the dual pivot row is binary64 cancellation noise.
// Summed across `supportCount` skipped rows, the total omitted perturbation stays at most `1e-4 * tolerance`,
// four orders of magnitude below the dual eligibility and pivot acceptance floor.
internal fun dualPivotRowAbsoluteDropLimit(tolerance: Double, supportCount: Int): Double =
    1e-4 * tolerance / maxOf(1, supportCount)

// Multiplier support for exact-mode dual/ray reconstruction: sparse LU residue relative to largest entry is
// near u * cond(B) (~1e-9), and column cancellation follows the simplex tolerance (1e-7).
internal const val MULTIPLIER_SUPPORT_TOLERANCE: Double = 1e-9
internal fun multiplierCancellationTolerance(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = simplexTolerance

// Exact-mode certification candidates (every candidate is checked in exact rational arithmetic): continued-
// fraction tolerance (~1e7 * UNIT_ROUNDOFF for ~16-digit doubles), target proximity (10x simplex tolerance),
// and cleanup primal pricing tolerance (~1e4 * UNIT_ROUNDOFF, well below simplex tolerance).
internal const val RECONSTRUCTION_TOLERANCE: Double = 1e-9
internal fun boundTargetTolerance(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = 10.0 * simplexTolerance
internal const val CLEANUP_PRICING_TOLERANCE: Double = 1e-12

// Exact duals: `2⁻⁶⁴`, the floor of a basic equation's terms relative to the largest row, below which the row
// reads against the largest instead (binary64 / 64-bit scale floor).
internal const val EXACT_DUAL_TERMS_FLOOR: Double = 5.421010862427522e-20

// Error-free transformations: binary64 underflow floor (`1e-250`, well above `MIN_NORMAL ≈ 2.2e-308`) below
// which Dekker two-product error terms may underflow, so the product counts as rounded.
internal const val ERROR_FREE_PRODUCT_FLOOR: Double = 1e-250

// Minimum tableau-cut violation score (fixed-node MIP A/B over 1e-5..1e-3, 3 seeds, tied verdicts and
// objectives); effective floor also respects 10x simplex feasibility tolerance.
internal const val DEFAULT_TABLEAU_MIN_VIOLATION: Double = 1e-4

// Numerical mixed-integer GMI tableau cut conditioning bounds: match cut-pool coefficient range
// (<=1e8 dynamism stays well inside binary64 precision above the 1e-7 feasibility tolerance), skip
// near-integral RHS fractional parts below 1e-4, and require basic-row accuracy within 1e-4 of 1.
internal const val TABLEAU_CUT_MIN_COEFF: Double = 1e-9
internal const val TABLEAU_CUT_MAX_COEFF: Double = 1e9
internal const val TABLEAU_CUT_MAX_DYNAMISM: Double = 1e8
internal const val TABLEAU_CUT_MIN_FRACTIONAL_PART: Double = 1e-4
internal const val TABLEAU_BASIC_RESIDUAL_LIMIT: Double = 1e-4

// Relative residual tolerance triggering adaptive basis refactorization in RefactorPolicyConfig, and the ceiling
// reached by adaptive backoff when fresh factorizations of an ill-conditioned basis stay near the base threshold
// (three orders of magnitude above base, still below TABLEAU_BASIC_RESIDUAL_LIMIT so gross corruption still rebuilds).
internal const val DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE: Double = 1e-8
internal const val DEFAULT_REFACTOR_MAX_RELATIVE_RESIDUAL_TOLERANCE: Double = 1e-5

// Adaptive residual-backoff margins: a fresh (updateCount == 0) factorization above 25% of the current residual
// threshold already consumes too much of the budget for repeated rebuilds to help, so tolerance backs off by 10x
// per level (matching the 10x headroom applied above an observed fresh residual, up to the ceiling).
internal const val REFACTOR_FRESH_RESIDUAL_NEAR_RATIO: Double = 0.25
internal const val REFACTOR_RESIDUAL_BACKOFF_FACTOR: Double = 10.0

// Minimum pivot magnitude in projected float elimination when proposing open-direction dual pivots; smaller pivots
// are skipped and fall back to rational vector reconstruction.
internal const val OPEN_PIVOT_MIN_MAGNITUDE: Double = 1e-10

// Artificial-bound binary64 ceiling: past 1e15 (~1/9 of binary64 2^53) a seated artificial bound swamps double
// precision, so dual widening hands off to the primal phase once further widening would exceed it.
internal const val ARTIFICIAL_BOUND_MAX_SEATED: Double = 1e15
