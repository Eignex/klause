package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.shl
import kotlin.math.floor
import kotlin.math.ln

// Fixed non-heuristic LP-engine constants: cancellation/checkpoint cadences, structural ceilings,
// work-accounting ratios, and cache-key / scalar-pool limits.

// Loop steps between two cancellation polls in simplex phases.
internal const val SIMPLEX_CANCEL_POLL: Int = 32

// Smallest active slice partitioned by the dual bound-flipping ratio test before finishing with an in-place
// insertion sort. Below 16 elements, linear insertion sort beats another 3-way partition pass.
internal const val DUAL_BFRT_PARTITION_CUTOFF: Int = 16

// Cached-column fraction threshold (`cachedCount * divisor >= numVars`) above which a dense carried-price
// update scans the contiguous `values` array branchlessly instead of walking the compact `cachedCols` list.
// Follows the 4-wide binary64 vector width (25% occupancy, matching `IndexedVector`'s dense-norm crossover),
// where sequential branchless AXPY breaks even with scalar indirect loads; validated in multi-seed LP/MIP A/B.
internal const val CARRIED_PRICE_DENSE_SCAN_DIVISOR: Int = 4

// Bound-flipping ratio test fallback guards against adversarial pivot orders: a partition that removes less
// than `1 / DUAL_BFRT_MIN_SHRINK_DIVISOR` of the active span counts as slow, and after
// `DUAL_BFRT_SLOW_SPLIT_LIMIT` consecutive slow splits pivot choice switches from median-of-3 to a
// deterministic pseudo-random index. Exceeding only changes pivot selection; termination stays guaranteed.
internal const val DUAL_BFRT_MIN_SHRINK_DIVISOR: Int = 4

internal const val DUAL_BFRT_SLOW_SPLIT_LIMIT: Int = 3

// Pivots run per checkpoint quantum in exact optimization; yields to checkpoint() and resumes up to pivotLimit.
@InternalKlauseApi
const val EXACT_OPTIMIZATION_PIVOT_QUANTUM: Int = 20

// Initial short-pivot slice run by exact continuation before checking whether full-effort continuation is requested;
// matches the exact optimization checkpoint quantum and resumes up to the caller's maxPivots when fullEffort is true.
@InternalKlauseApi
const val EXACT_CONTINUATION_SHORT_PIVOTS: Int = 20

// Upper bound on equilibration scaling passes validated by LpScalingOptions and reserved in scaling work.
internal const val MAX_EQUILIBRATION_PASSES: Int = 8

// Allocation allowance per unit of funded certification work when the caller passes only a work limit: matches the
// meter's per-entry and per-coordinate accounting so allocation scales with funded work rather than clipping first.
// Exceeding it declines certification with ALLOCATION and leaves the LP result unknown.
@InternalKlauseApi
const val RECONSTRUCTION_BYTES_PER_WORK: Long = 64L

// Must satisfy `Int128.ceilDivPow2`'s 0..62 and `1L shl k`.
@InternalKlauseApi
const val MAX_DUAL_SCALE_BITS: Int = 40

// Exceeding MAX_EXACT_STATE_KEY_VALUES skips LpCounterResults caching (and invalidates the prior unkeyed cache entry
// in LpExactContinuation); values outside COMPACT_AUTHORITY_SCALAR_RADIUS allocate fresh scalars.
@InternalKlauseApi
const val MAX_EXACT_STATE_KEY_VALUES: Long = 4096L

internal const val COMPACT_AUTHORITY_SCALAR_RADIUS: Int = 8

// Residual quality sampling cadence (basis solves per check) and maximum adaptive backoff level (3 doublings:
// 8 -> 16 -> 32 -> 64 solves per check, paired with 4x tolerance steps up to the ceiling). Exceeding the level
// cap keeps sampling at the widest cadence and never suppresses non-finite or above-ceiling residuals.
internal const val REFACTOR_RESIDUAL_SAMPLE_INTERVAL: Int = 8

internal const val REFACTOR_MAX_RESIDUAL_BACKOFF_LEVEL: Int = 3

// Even with a fully structural basis, n - m columns remain to price. In fixed-work comparisons
// the shorter interval lost proofs with only a few hundred such columns. A floor of 512 keeps
// the interval on wide relaxations even as cuts add rows and reduce the column-to-row ratio.
internal const val MIN_NONBASIC_COLUMNS_FOR_SHORT_REFACTOR: Int = 512

// Rebuild after this many consecutive updates in one wide solve. At 160, long root LPs needed
// fewer pivots while short warm starts could still amortize a rebuild across nodes.
internal const val SINGLE_SOLVE_REFACTOR_UPDATES: Int = 160

// At two rows per structural column at least half the basis must be unit slacks. Only consider
// earlier work-based rebuilds on such bases once one solve has made a basis worth of updates.
internal const val TALL_REFACTOR_ROWS_PER_COLUMN: Int = 2

// A 64-update interval improved active LP throughput over 200 on sustained tall solves. Keep
// accumulating work past this minimum until it covers the cost of the installed factors.
internal const val TALL_SOLVE_REFACTOR_UPDATES: Int = 64

// Work-flush and cancellation-poll batch during open-column dual repair in `FloatDeductionCertificate`; matches the
// 256-step poll cadence used across simplex and retained-line scans.
internal const val FLOAT_DUAL_REPAIR_POLL_BATCH: Int = 256

// Every heuristic tuning constant of the LP engine, carried on LpSolveContext so lab sweeps can override individual
// values via .copy(...) without touching defaults or adding public options. Float margin defaults live in
// `FloatLpMargins.kt` so they can be read beside the engine tolerances.
@Suppress("LongParameterList")
@InternalKlauseApi
data class LpEngineTuning(
    // Updates folded into the basis before a routine UPDATE_LIMIT rebuild. Fixed-node multi-seed MIP A/B across
    // 39 MIPLIB/OR-Lib instances cut root UPDATE_LIMIT refactors ~69% on large bases (`acc-tight5`) and improved
    // proven optima (+6) while residual sampling, fill-growth (5x), and solve-work-growth (2x) triggers still
    // rebuild earlier whenever accuracy or sparsity degrades.
    val defaultRefactorUpdateLimit: Int = 200,
    // Minimum basis update count at optimality on non-root child solves (depth > 0) before checking source
    // primal/bound residuals for a single fresh basis recovery rebuild. Root and standalone solves with checked
    // residuals verify on any updated basis (updates >= 1); 64 keeps short warm-started child LPs free of
    // extra refactors while catching primal drift over longer chains up to defaultRefactorUpdateLimit (200).
    val optimalResidualCheckMinUpdates: Int = 64,
    // Relative residual tolerance and adaptive backoff ceiling for basis refactorization (`FloatLpMargins.kt`).
    val refactorRelativeResidualTolerance: Double = DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE,
    val refactorMaxRelativeResidualTolerance: Double = DEFAULT_REFACTOR_MAX_RELATIVE_RESIDUAL_TOLERANCE,
    // Primal phases: blandStallBase activates Bland anti-cycling pivot order on stalls; primalRefreshInterval clears
    // carried basic values and duals and recomputes from basis factors; primalDevexMinRows skips Devex weight
    // allocation and updates on tiny models where plain pricing already finishes in a few pivots.
    val blandStallBase: Int = 50,
    val primalRefreshInterval: Int = 8,
    val primalDevexMinRows: Int = 8,
    // Dual phase: stall threshold triggers cost perturbation on net zero-step / Harris-ministep stalls
    // (`maxOf(dualStallThreshold, minOf(2 * m, dualStallMaxThreshold))`, relieved by `dualStallRelief` on
    // non-degenerate steps). Capping the row-scaled stall threshold at `dualStallMaxThreshold` (96, chosen over a
    // fixed-node sweep of 64..512 on degenerate MIP/LP relaxations) keeps large dual-degenerate bases from burning
    // `2 * m` consecutive zero-step pivots before breaking degeneracy; exceeding it installs cost perturbation
    // without stopping the solve. `dualStallEpochFactor` bounds total dual pivots per perturbation epoch against
    // the uncapped `maxOf(dualStallThreshold, 2 * m)` so oscillating Harris micro-steps still escalate while
    // productive solves on large bases are not perturbed early. `theorySampleLimit` caps zero-objective entering
    // candidates probed for minimum bound support.
    val dualStallThreshold: Int = 48,
    val dualStallMaxThreshold: Int = 96,
    val dualStallRelief: Int = 4,
    val dualStallEpochFactor: Int = 4,
    val theorySampleLimit: Int = 8,
    // Dual pricing. A Devex weight below devexWeightThreshold of the computed pivotal-row norm is corrected up to
    // devexMaxCorrectionRetries times per iteration (exceeding accepts the current row with its exact weight so
    // underestimated rows cannot trigger an unbounded BTRAN storm). Devex reference frameworks reset only after
    // devexDualResetMinPivots / devexPrimalResetMinPivots (or a multiple of m) pivots rather than on every LU
    // refactorization. The steepest-edge constants decide when dense weight solves switch the pricing to Devex.
    // Models with fewer rows than minIndexedLeavingRows use a dense scan instead of the indexed leaving heap.
    // When active BTRAN rows carry at least `dualPivotRowDenseRatio * numVars` matrix entries, pivot-row
    // assembly switches from epoch-marked sparse scatter to a pre-zeroed branchless dense scatter and
    // sequential column scans, avoiding random epoch checks and touched-list indirection on dense rows.
    val devexWeightThreshold: Double = 0.25,
    val devexMaxCorrectionRetries: Int = 4,
    val devexDualResetMinPivots: Int = 500,
    val devexPrimalResetMinPivots: Int = 250,
    val dseMinWeight: Double = DEFAULT_DSE_MIN_WEIGHT,
    val dseMinAdaptiveRows: Int = 32,
    val dseMaxDensity: Double = 0.08,
    val dseDenseSwitchCount: Int = 6,
    val minIndexedLeavingRows: Int = 64,
    val dualPivotRowDenseRatio: Double = 0.5,
    // Minimum relative pivot ratio in triangular crash basis construction (default in `FloatLpMargins.kt`).
    val minCrashPivotRatio: Double = DEFAULT_MIN_CRASH_PIVOT_RATIO,
    // Artificial bounds of the dual phase: scale initial box by artificialBoundFactor clamped to
    // [artificialBoundFloor, artificialBoundCeiling], and widen seated bounds by the same factor until the next
    // widening would exceed ARTIFICIAL_BOUND_MAX_SEATED (`1e15`, where a seat swamps double precision).
    val artificialBoundFactor: Double = 1e3,
    val artificialBoundFloor: Double = 1e6,
    val artificialBoundCeiling: Double = 1e9,
    // Maximum cost-perturbation rounds installed during one dual solve; stalling after perturbation is exhausted or
    // declined hands off to primal simplex (with Bland anti-cycling).
    val perturbationMaxRounds: Int = 3,
    val perturbationBaseScale: Double = DEFAULT_PERTURBATION_BASE_SCALE,
    val perturbationMaxHealRatio: Double = DEFAULT_PERTURBATION_MAX_HEAL_RATIO,
    // Certification of a float optimum: the share of the remaining budget the exact duals may take, and the pivots
    // of the cleanup solve that follows when they do not settle it; exceeding either falls through to certifyLpResult.
    val exactDualBudgetFraction: Double = 0.5,
    val cleanupPivots: Int = 100,
    // Exact duals. Reconstruction first tries at exactDualFirstAttemptBits and then at each quarter more; the margin
    // keeps the precision estimate below the bits the residual actually vouches for.
    val exactDualFirstAttemptBits: Int = 128,
    val exactDualPrecisionMargin: Int = 40,
    // A refinement whose precision gains fewer bits than exactDualMinGainBits over exactDualStallSteps aborts
    // exactBasisDuals with STALLED and falls through to cleanup and exact certification.
    val exactDualMinGainBits: Int = 4,
    val exactDualStallSteps: Int = 3,
    // Rational reconstruction for duals, rays, and exact primal points. Denominators above
    // reconstructionMaxDenominator are not plausibly what a float was rounded from; exceeding returns null and callers
    // fall back to exact reconstruction, refinement, basis verification, or continuation. reconstructionFloorBits sets
    // the smallest denominator bound `2^k` given to a round.
    val reconstructionMaxDenominator: Long = 1L shl 40,
    val reconstructionFloorBits: Int = 24,
    // Maximum projected matrix cells admitted by open-pivot dual reconstruction; larger blocks return null and fall
    // back to rational vector reconstruction.
    val openPivotMaxCells: Int = 16384,
    // Exact point repair caps; exceeding declines with CANDIDATE and falls through to refinement, exact basis
    // verification, and exact continuation.
    val maxPointRepairs: Int = 4,
    val maxPointRepairCandidates: Int = 32,
    // Row count above which requested sparse exact-point recovery runs before exact basis factorization in refinement.
    // Below it, direct basis verification is cheap enough that scanning for a point first adds overhead; exceeding it
    // only changes certification order and falls back to refinement when point recovery declines.
    val sparsePointRecoveryMinRows: Int = 128,
    // Integer dual bounds: the power of two that scales the multipliers. The default is fine enough to keep rounding
    // loss negligible; `chooseScale` caps it. If rounding fails or 128-bit arithmetic overflows, callers fall back to
    // exact rational Lagrangian bounds or refinement.
    val defaultDualScaleBits: Int = 40,
    // Exact folds one Farkas ray may take before its check; exceeding returns null and falls back to an uncited
    // refutation ray or parent route.
    val maxExactFarkasFolds: Int = 8,
    // Minimum tableau-cut violation score (default in `FloatLpMargins.kt`), largest candidate divisors evaluated
    // per tableau row, and exact-rational bit-width ceiling for mixed-integer GMI cut generation; candidates
    // exceeding these caps are skipped while keeping the base relaxation sound.
    val tableauMinViolation: Double = DEFAULT_TABLEAU_MIN_VIOLATION,
    val maxTableauCutDivisors: Int = 32,
    val maxTableauExactBits: Int = 128,
    // Retained component deductions: exceeding cache bytes skips caching and recomputes on miss; excess unadmitted
    // blocks are packed into block-diagonal groups.
    val maxComponentDeductionCacheBytes: Long = 8L * 1024L * 1024L,
    val maxUnadmittedComponentOwners: Int = 128,
    // Pre-float retained exact-continuation backoff on sustained decline streaks.
    // Threshold (4) tolerates brief transient misses before backing off 100%-declining streaks observed on strict
    // QF_LRA queries; the exponential skip window (4..256) keeps amortized overhead under 1% while periodically
    // re-probing and resetting immediately on any accepted result or fresh continuation tableau. Exceeding skips only
    // the pre-float shortcut and falls through to the ordinary float solve and exact certification ladder.
    val retainedFeasibilityBackoffThreshold: Int = 4,
    val retainedFeasibilityBackoffInitial: Int = 4,
    val retainedFeasibilityBackoffMax: Int = 256,
    // Primal-only exact rational-basis backoff on repeated strict-endpoint rejections (STRICT_COLUMN_ENDPOINT or
    // STRICT_LOGICAL_ENDPOINT) when float reconstruction has already rejected at a strict endpoint.
    // Threshold (4) lets borderline rounding cases try exact basis factorization first before backing off sustained
    // strict-endpoint streaks with an exponential skip window (4..256) that resets on any accepted basis witness.
    // Exceeding skips only primal-only exact basis factorization on strict-endpoint candidates and falls through to
    // strict-margin refinement and exact continuation.
    val strictEndpointBasisBackoffThreshold: Int = 4,
    val strictEndpointBasisBackoffInitial: Int = 4,
    val strictEndpointBasisBackoffMax: Int = 256,
) {
    init {
        validateSimplex()
        validateCertificationAndComponents()
    }

    val reconstructionFloor: BigInt get() = BIG_ONE shl reconstructionFloorBits

    // Continued-fraction term bound derived from `reconstructionMaxDenominator`: convergent denominators grow at least
    // as fast as Fibonacci numbers (`1 / log2(phi) < 1.5`), so `floor(log2(D)) * 3 / 2 + 4` strictly exceeds the
    // Fibonacci index passing `D` for all `D >= 1`, and equals 64 at the default `2^40`.
    val reconstructionMaxTerms: Int
        get() {
            val bits = 63 - reconstructionMaxDenominator.countLeadingZeroBits()
            return (bits * 3) / 2 + 4
        }

    // Widening rounds before the basis goes to the primal: derived from how many `artificialBoundFactor` steps fit
    // between `artificialBoundCeiling` and `ARTIFICIAL_BOUND_MAX_SEATED` (`1e15`); equals 2 at defaults.
    val maxArtificialWidenings: Int
        get() = if (artificialBoundCeiling >= ARTIFICIAL_BOUND_MAX_SEATED) {
            0
        } else {
            val ratio = ln(ARTIFICIAL_BOUND_MAX_SEATED / artificialBoundCeiling) / ln(artificialBoundFactor)
            if (!ratio.isFinite() || ratio <= 0.0) {
                0
            } else {
                minOf(floor(ratio + ROUNDING_MARGIN), Int.MAX_VALUE.toDouble()).toInt()
            }
        }

    private fun validateSimplex() {
        require(defaultRefactorUpdateLimit >= 1) { "defaultRefactorUpdateLimit must be positive" }
        require(optimalResidualCheckMinUpdates >= 1) { "optimalResidualCheckMinUpdates must be positive" }
        require(refactorRelativeResidualTolerance.isFinite() && refactorRelativeResidualTolerance > 0.0) {
            "refactorRelativeResidualTolerance must be positive"
        }
        require(refactorMaxRelativeResidualTolerance.isFinite() && refactorMaxRelativeResidualTolerance > 0.0) {
            "refactorMaxRelativeResidualTolerance must be positive"
        }
        require(blandStallBase >= 0) { "blandStallBase must be non-negative" }
        require(primalRefreshInterval >= 1) { "primalRefreshInterval must be positive" }
        require(primalDevexMinRows >= 1) { "primalDevexMinRows must be positive" }
        require(dualStallThreshold >= 1) { "dualStallThreshold must be positive" }
        require(dualStallMaxThreshold >= 1) { "dualStallMaxThreshold must be positive" }
        require(dualStallRelief >= 0) { "dualStallRelief must be non-negative" }
        require(dualStallEpochFactor >= 1) { "dualStallEpochFactor must be positive" }
        require(theorySampleLimit >= 1) { "theorySampleLimit must be positive" }
        require(devexWeightThreshold.isFinite() && devexWeightThreshold > 0.0 && devexWeightThreshold <= 1.0) {
            "devexWeightThreshold must be in (0, 1]"
        }
        require(devexMaxCorrectionRetries >= 1) { "devexMaxCorrectionRetries must be positive" }
        require(devexDualResetMinPivots >= 1) { "devexDualResetMinPivots must be positive" }
        require(devexPrimalResetMinPivots >= 1) { "devexPrimalResetMinPivots must be positive" }
        require(dseMinWeight.isFinite() && dseMinWeight > 0.0) { "dseMinWeight must be positive" }
        require(dseMinAdaptiveRows >= 1) { "dseMinAdaptiveRows must be positive" }
        require(dseMaxDensity.isFinite() && dseMaxDensity > 0.0 && dseMaxDensity <= 1.0) {
            "dseMaxDensity must be in (0, 1]"
        }
        require(dseDenseSwitchCount >= 1) { "dseDenseSwitchCount must be positive" }
        require(minIndexedLeavingRows >= 1) { "minIndexedLeavingRows must be positive" }
        require(dualPivotRowDenseRatio.isFinite() && dualPivotRowDenseRatio > 0.0) {
            "dualPivotRowDenseRatio must be positive"
        }
        require(minCrashPivotRatio.isFinite() && minCrashPivotRatio > 0.0 && minCrashPivotRatio <= 1.0) {
            "minCrashPivotRatio must be in (0, 1]"
        }
        require(artificialBoundFactor.isFinite() && artificialBoundFactor > 1.0) {
            "artificialBoundFactor must be greater than 1"
        }
        require(artificialBoundFloor.isFinite() && artificialBoundFloor > 0.0) {
            "artificialBoundFloor must be positive"
        }
        require(artificialBoundCeiling.isFinite() && artificialBoundCeiling > 0.0) {
            "artificialBoundCeiling must be positive"
        }
        require(perturbationMaxRounds >= 0) { "perturbationMaxRounds must be non-negative" }
        require(perturbationBaseScale.isFinite() && perturbationBaseScale > 0.0) {
            "perturbationBaseScale must be positive"
        }
        require(perturbationMaxHealRatio.isFinite() && perturbationMaxHealRatio > 0.0) {
            "perturbationMaxHealRatio must be positive"
        }
    }

    private fun validateCertificationAndComponents() {
        require(exactDualBudgetFraction.isFinite() && exactDualBudgetFraction > 0.0 && exactDualBudgetFraction <= 1.0) {
            "exactDualBudgetFraction must be in (0, 1]"
        }
        require(cleanupPivots >= 0) { "cleanupPivots must be non-negative" }
        require(exactDualFirstAttemptBits >= 1) { "exactDualFirstAttemptBits must be positive" }
        require(exactDualPrecisionMargin >= 0) { "exactDualPrecisionMargin must be non-negative" }
        require(exactDualMinGainBits >= 1) { "exactDualMinGainBits must be positive" }
        require(exactDualStallSteps >= 1) { "exactDualStallSteps must be positive" }
        require(reconstructionMaxDenominator >= 1L) { "reconstructionMaxDenominator must be positive" }
        require(reconstructionFloorBits in 1..60) { "reconstructionFloorBits must be in [1, 60]" }
        require(openPivotMaxCells >= 0) { "openPivotMaxCells must be non-negative" }
        require(maxPointRepairs >= 0) { "maxPointRepairs must be non-negative" }
        require(maxPointRepairCandidates >= 0) { "maxPointRepairCandidates must be non-negative" }
        require(sparsePointRecoveryMinRows >= 0) { "sparsePointRecoveryMinRows must be non-negative" }
        require(defaultDualScaleBits in 0..MAX_DUAL_SCALE_BITS) {
            "defaultDualScaleBits must be in [0, $MAX_DUAL_SCALE_BITS]"
        }
        require(maxExactFarkasFolds >= 0) { "maxExactFarkasFolds must be non-negative" }
        require(tableauMinViolation.isFinite() && tableauMinViolation > 0.0) { "tableauMinViolation must be positive" }
        require(maxTableauCutDivisors >= 0) { "maxTableauCutDivisors must be non-negative" }
        require(maxTableauExactBits >= 1) { "maxTableauExactBits must be positive" }
        require(maxComponentDeductionCacheBytes >= 0L) { "maxComponentDeductionCacheBytes must be non-negative" }
        require(maxUnadmittedComponentOwners >= 1) { "maxUnadmittedComponentOwners must be positive" }
        require(retainedFeasibilityBackoffThreshold >= 1) { "retainedFeasibilityBackoffThreshold must be positive" }
        require(retainedFeasibilityBackoffInitial >= 1) { "retainedFeasibilityBackoffInitial must be positive" }
        require(retainedFeasibilityBackoffMax >= retainedFeasibilityBackoffInitial) {
            "retainedFeasibilityBackoffMax must be at least retainedFeasibilityBackoffInitial"
        }
        require(strictEndpointBasisBackoffThreshold >= 1) { "strictEndpointBasisBackoffThreshold must be positive" }
        require(strictEndpointBasisBackoffInitial >= 1) { "strictEndpointBasisBackoffInitial must be positive" }
        require(strictEndpointBasisBackoffMax >= strictEndpointBasisBackoffInitial) {
            "strictEndpointBasisBackoffMax must be at least strictEndpointBasisBackoffInitial"
        }
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT = LpEngineTuning()
    }
}
