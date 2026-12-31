package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.UNIT_ROUNDOFF

// Every float margin of the LP engine, in one place so that each can be read against the others. A margin
// below the simplex tolerances trusts the engine further than the engine promises; one above them discards
// evidence the engine did establish.

// Default simplex tolerances, matching the numerical source default feasibility slack (1e-7). Exact-mode
// solves run the float simplex at this default for guidance and certify every claim in exact arithmetic.
@InternalKlauseApi
const val SIMPLEX_FEASIBILITY_TOLERANCE: Double = 1e-7

@InternalKlauseApi
const val SIMPLEX_TOLERANCE: Double = SIMPLEX_FEASIBILITY_TOLERANCE

// Bounds within which a solve's source feasibility tolerance drives the binary64 simplex: below 1e-9 basis
// update drift prevents convergence; above 1e-4 pivot zeroing and 10x integrality noise grow unsafe.
@InternalKlauseApi
const val MIN_SIMPLEX_TOLERANCE: Double = 1e-9

@InternalKlauseApi
const val MAX_SIMPLEX_TOLERANCE: Double = 1e-4

// Maps a solve's source feasibility tolerance to the simplex's working primal feasibility tolerance.
@InternalKlauseApi
fun simplexToleranceFor(sourceTolerance: Double): Double =
    if (sourceTolerance.isFinite() && sourceTolerance > 0.0) {
        sourceTolerance.coerceIn(MIN_SIMPLEX_TOLERANCE, MAX_SIMPLEX_TOLERANCE)
    } else {
        SIMPLEX_FEASIBILITY_TOLERANCE
    }

// Dual pricing, zero-rate and pivot-floor tolerance: follows the simplex feasibility tolerance.
@InternalKlauseApi
fun simplexDualTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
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

// Largest share of remaining carried-pricing drift allowance that the pivot-row upper bound may spend in one
// pivot without computing exact per-column rounding ratios. At 1/512, even 200 consecutive fast pivots up to
// `defaultRefactorUpdateLimit` consume at most `1 - (511/512)^200 < 33%` of remaining drift and cannot exhaust
// the allowance on their own; larger bounds fall back to exact per-column drift.
internal const val CARRIED_PRICE_FAST_DRIFT_BUDGET_SHARE: Double = 1.0 / 512.0

// Binary64 rounding factor `> 1 / (1 - u) + MIN_NORMAL` bounding `max(|v|, |change|) / max(1, |v - change|)` by
// `(1 + |change|) * CARRIED_PRICE_FAST_DRIFT_SAFETY` and propagating `maxAbs` across fast carried updates.
internal const val CARRIED_PRICE_FAST_DRIFT_SAFETY: Double = 1.0 + 4.0 * UNIT_ROUNDOFF

// Binary64 overflow guard for fast carried-price updates: `maxAbs + maxChange <= Double.MAX_VALUE / 4` keeps
// `value - change` finite without per-column finiteness checks, and `refresh()` zeros stale slots once prior
// cached values exceed a quarter of this ceiling so uncached slots touched by dense AXPY never drift to Inf.
internal const val CARRIED_PRICE_MAX_FAST_VALUE: Double = Double.MAX_VALUE * 0.25
internal const val CARRIED_PRICE_MAX_RETAINED_VALUE: Double = CARRIED_PRICE_MAX_FAST_VALUE * 0.25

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
@InternalKlauseApi
fun lpIntegralityTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Float evidence: tolerance under which numerical dual feasibility and Farkas refutations are read; follows
// the simplex feasibility tolerance. A reduced cost summed from k terms carries at most `(k + 4)·u·Σ|terms|`.
@InternalKlauseApi
fun floatEvidenceTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    feasibilityTolerance

// Duals from a float basis solve carry binary64 conditioning residual (~1e4 * UNIT_ROUNDOFF) beyond summation
// rounding. Purely relative, so a column priced only by tiny terms keeps a tiny margin; capped by tolerance.
@InternalKlauseApi
const val DUAL_NOISE: Double = 1e-12

// Relative residual ceiling when checking that a primal recession ray satisfies every scaled row `A_s·d = 0`:
// LU FTRAN conditioning on a scaled basis carries up to `DUAL_NOISE` (~1e4 * UNIT_ROUNDOFF) relative error,
// tightened with `feasibilityTolerance` so a near-parallel row violated near `feasibilityTolerance` is still
// rejected while genuine binary64 FTRAN rounding never triggers an unscaled fallback.
internal fun recessionRowResidualTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    minOf(DUAL_NOISE, 1e-3 * feasibilityTolerance)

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
@InternalKlauseApi
const val NEGLIGIBLE_DUAL: Double = 1e-15

// Per-row contribution ceiling below which a BTRAN entry in the dual pivot row is binary64 cancellation noise.
// Summed across `supportCount` skipped rows, the total omitted perturbation stays at most `1e-4 * tolerance`,
// four orders of magnitude below the dual eligibility and pivot acceptance floor.
internal fun dualPivotRowAbsoluteDropLimit(tolerance: Double, supportCount: Int): Double =
    1e-4 * tolerance / maxOf(1, supportCount)

// Binary64 summation-rounding inflation for the dual pivot-row entry bound `max_j |ρ·A_j|`: summing `k` row
// contributions in binary64 can under-round the bound and over-round a column entry by `γ_k ≈ k·u` each, so
// `1 + 4·k·u` strictly covers `(1 + γ_k) / (1 - γ_k)` for every `Int` support count.
internal fun dualPivotEntryBound(rawBound: Double, supportCount: Int): Double =
    rawBound * (1.0 + 4.0 * maxOf(1, supportCount) * UNIT_ROUNDOFF)

// Per-column cancellation noise floor for a multi-term dual pivot row entry `ρ·A_j`: a sum of `terms >= 2`
// binary64 products carries summation rounding `(terms + 4) * UNIT_ROUNDOFF` and basis-solve roundoff
// `ROUNDING_MARGIN` relative to `Σ|ρ_i·A_{i,j}|`. Single-term entries cannot cancel and keep zero floor;
// entries within this relative floor are checked against an independent FTRAN on fresh LU factors before being
// discarded as noise.
internal fun dualPivotColumnCancellationNoise(terms: Int, magnitudeSum: Double): Double =
    if (terms < 2) 0.0 else maxOf((terms + 4) * UNIT_ROUNDOFF, ROUNDING_MARGIN) * magnitudeSum

// Relative binary64 BTRAN noise floor for a dual pivot-row component `ρ_i` against `‖ρ‖₂`: shares
// `NEGLIGIBLE_DUAL` (~9 * UNIT_ROUNDOFF). Entries within this floor are checked against fresh-LU FTRAN and
// compensated residual refinement, preserving genuine small pivots.
internal fun dualPivotBtranEntryNoise(pivotRowNorm: Double): Double = NEGLIGIBLE_DUAL * pivotRowNorm

// Maximum relative discrepancy between BTRAN `ρ·A_j` and independent FTRAN `(B⁻¹A_j)[r]` on fresh LU factors
// for a near-cancelling small pivot to be confirmed as genuine rather than binary64 cancellation noise. Genuine
// small pivots agree to many digits; cancellation artifacts disagree in their leading digit.
internal const val DUAL_SMALL_PIVOT_CONFIRMATION_TOLERANCE: Double = 0.1

// Multiplier support for exact-mode dual/ray reconstruction: sparse LU residue relative to largest entry is
// near u * cond(B) (~1e-9), and column cancellation follows the simplex tolerance (1e-7).
@InternalKlauseApi
const val MULTIPLIER_SUPPORT_TOLERANCE: Double = 1e-9

@InternalKlauseApi
fun multiplierCancellationTolerance(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = simplexTolerance

// Exact-mode certification candidates (every candidate is checked in exact rational arithmetic): continued-
// fraction tolerance (~1e7 * UNIT_ROUNDOFF for ~16-digit doubles), target proximity (10x simplex tolerance),
// and cleanup primal pricing tolerance (~1e4 * UNIT_ROUNDOFF, well below simplex tolerance).
@InternalKlauseApi
const val RECONSTRUCTION_TOLERANCE: Double = 1e-9

@InternalKlauseApi
fun boundTargetTolerance(simplexTolerance: Double = SIMPLEX_TOLERANCE): Double = 10.0 * simplexTolerance

@InternalKlauseApi
const val CLEANUP_PRICING_TOLERANCE: Double = 1e-12

// Exact duals: `2⁻⁶⁴`, the floor of a basic equation's terms relative to the largest row, below which the row
// reads against the largest instead (binary64 / 64-bit scale floor).
@InternalKlauseApi
const val EXACT_DUAL_TERMS_FLOOR: Double = 5.421010862427522e-20

// Minimum tableau-cut violation score (fixed-node MIP A/B over 1e-5..1e-3, 3 seeds, tied verdicts and
// objectives); effective floor also respects 10x simplex feasibility tolerance.
internal const val DEFAULT_TABLEAU_MIN_VIOLATION: Double = 1e-4

// Conditioning bounds of a numerical mixed-integer cut row, from the tableau or from model rows: a coefficient range
// of <=1e8 dynamism stays well inside binary64 precision above the 1e-7 feasibility tolerance. A tableau cut also
// skips near-integral RHS fractional parts below 1e-4 and requires basic-row accuracy within 1e-4 of 1.
@InternalKlauseApi
const val TABLEAU_CUT_MIN_COEFF: Double = 1e-9

@InternalKlauseApi
const val TABLEAU_CUT_MAX_COEFF: Double = 1e9

@InternalKlauseApi
const val TABLEAU_CUT_MAX_DYNAMISM: Double = 1e8

internal const val TABLEAU_CUT_MIN_FRACTIONAL_PART: Double = 1e-4
internal const val TABLEAU_BASIC_RESIDUAL_LIMIT: Double = 1e-4

// Open-sided column stabilization in numerical GMI tableau cuts (`deriveNumericalGmiCut`): when an open-sided
// basic column cancels to zero mathematically, its directed binary64 enclosure `[aLo, aHi]` straddles zero and
// leaves a tiny negative shifted coefficient that cannot be relaxed over an infinite span. Nudging `Bᵀ·ρ` by
// `max(OPEN_COLUMN_NUDGE_FACTOR * err, OPEN_COLUMN_MIN_NUDGE)` (capped at `OPEN_COLUMN_MAX_NUDGE`, well below
// `TABLEAU_CUT_MIN_FRACTIONAL_PART`) moves the enclosure strictly positive so MIR rounding maps it to zero.
internal const val OPEN_COLUMN_NUDGE_FACTOR: Double = 16.0
internal const val OPEN_COLUMN_MIN_NUDGE: Double = 1e-12
internal const val OPEN_COLUMN_MAX_NUDGE: Double = 1e-6

// Largest negative magnitude to which a residual tiny negative coefficient (`(-TABLEAU_CUT_MIN_COEFF, 0)`) on an
// open-sided column may be weakened (making `alpha·z <= rhs` strictly looser for `z >= 0`) so cut dynamism stays
// within `TABLEAU_CUT_MAX_DYNAMISM`. The headroom ratio reserves half of `TABLEAU_CUT_MAX_DYNAMISM` so unshifting
// and subsequent cut normalization never push the weakened entry across the dynamism limit; values needing larger
// weakening are rejected instead of distorting the cut.
internal const val TABLEAU_CUT_OPEN_NEG_WEAKEN_CAP: Double = 1e-5
internal const val TABLEAU_CUT_OPEN_NEG_DYNAMISM_HEADROOM: Double = 0.5

// Target reduced-cost floor and cap when nudging float duals onto the finite side of an open-sided structural column
// in `FloatDeductionCertificate`: the floor sits well above binary64 summation rounding (`~1e-15`) and well below
// simplex feasibility (`1e-7`), and the cap scales with `feasibilityTolerance` (with 2x `target` headroom when
// large objective scaling makes `OPEN_COLUMN_NUDGE_FACTOR * error` dominate) to reject genuine dual infeasibility.
internal const val OPEN_DUAL_MIN_TARGET: Double = 1e-13
internal fun openDualNudgeCap(feasibilityTolerance: Double, target: Double): Double =
    maxOf(2.0 * target, 10.0 * feasibilityTolerance)

// Relative residual tolerance triggering adaptive basis refactorization in RefactorPolicyConfig, and the ceiling
// reached by adaptive backoff when fresh factorizations of an ill-conditioned basis exceed the base threshold
// (stays strictly below TABLEAU_BASIC_RESIDUAL_LIMIT = 1e-4 so gross corruption always triggers recovery).
internal const val DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE: Double = 1e-8
internal const val DEFAULT_REFACTOR_MAX_RELATIVE_RESIDUAL_TOLERANCE: Double = 5e-5

// Adaptive residual-backoff headroom: when a fresh (updateCount == 0) factorization itself exceeds the current
// residual threshold, tolerance backs off by 4x per level (and 4x above the observed fresh residual, up to the
// ceiling) so genuine update drift beyond 4x the fresh floor still triggers recovery before singularity.
internal const val REFACTOR_RESIDUAL_BACKOFF_FACTOR: Double = 4.0

// Minimum pivot magnitude in projected float elimination when proposing open-direction dual pivots; smaller pivots
// are skipped and fall back to rational vector reconstruction.
@InternalKlauseApi
const val OPEN_PIVOT_MIN_MAGNITUDE: Double = 1e-10

// Artificial-bound binary64 ceiling: past 1e15 (~1/9 of binary64 2^53) a seated artificial bound swamps double
// precision, so dual widening hands off to the primal phase once further widening would exceed it.
internal const val ARTIFICIAL_BOUND_MAX_SEATED: Double = 1e15

// Objective-cost magnitude window outside which `LpScalingView` shifts all objective costs by a shared power of
// two so duals and reduced costs stay well-conditioned against `SIMPLEX_FEASIBILITY_TOLERANCE`: above 1e7,
// binary64 roundoff (~1.1e-9) approaches the 1e-7 dual tolerance; below 1e-3, nonzero costs sit within four
// orders of magnitude of the 1e-7 dual tolerance and risk being priced as zero. When scaling down, every nonzero
// scaled cost must remain at least `LP_COST_SCALING_DOWN_MIN_MAGNITUDE` (`0.5`, half a unit) so widely ranged
// objectives never compress small source-unit reduced costs toward the simplex pricing tolerance.
internal const val LP_COST_SCALING_MIN_MAGNITUDE: Double = 1e-3
internal const val LP_COST_SCALING_MAX_MAGNITUDE: Double = 1e7
internal const val LP_COST_SCALING_DOWN_MIN_MAGNITUDE: Double = 0.5

// Largest-entry range within which a row keeps its source scale when equilibration is retired after a numerical
// failure: shares the `TABLEAU_CUT_*` dynamic bounds (`[1e-9, 1e9]`). A row outside it, such as a denominator-cleared
// row near `2^53`, is normalized, since its unit slack would read as zero against `SIMPLEX_FEASIBILITY_TOLERANCE`.
internal const val FALLBACK_ROW_MIN_MAGNITUDE: Double = TABLEAU_CUT_MIN_COEFF
internal const val FALLBACK_ROW_MAX_MAGNITUDE: Double = TABLEAU_CUT_MAX_COEFF
