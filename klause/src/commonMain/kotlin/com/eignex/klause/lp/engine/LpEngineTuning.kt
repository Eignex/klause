package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.shl

// Fixed non-heuristic LP-engine constants: cancellation/checkpoint cadences, structural ceilings,
// work-accounting ratios, and cache-key / scalar-pool limits.

// Loop steps between two cancellation polls in simplex phases.
internal const val SIMPLEX_CANCEL_POLL: Int = 32

// Pivots run per checkpoint quantum in exact optimization; yields to checkpoint() and resumes up to pivotLimit.
internal const val EXACT_OPTIMIZATION_PIVOT_QUANTUM: Int = 20

// Upper bound on equilibration scaling passes validated by LpScalingOptions and reserved in scaling work.
internal const val MAX_EQUILIBRATION_PASSES: Int = 8

// Allocation allowance per unit of funded certification work when the caller passes only a work limit: matches the
// meter's per-entry and per-coordinate accounting so allocation scales with funded work rather than clipping first.
// Exceeding it declines certification with ALLOCATION and leaves the LP result unknown.
internal const val RECONSTRUCTION_BYTES_PER_WORK: Long = 64L

// Must satisfy `Int128.ceilDivPow2`'s 0..62 and `1L shl k`.
internal const val MAX_DUAL_SCALE_BITS: Int = 40

// Exceeding MAX_EXACT_STATE_KEY_VALUES skips LpCounterResults caching (and throws RESUME_KEY in LpExactContinuation
// when a prior continuation was cached without exactState); values outside COMPACT_AUTHORITY_SCALAR_RADIUS allocate
// fresh scalars.
internal const val MAX_EXACT_STATE_KEY_VALUES: Long = 4096L
internal const val COMPACT_AUTHORITY_SCALAR_RADIUS: Int = 8

// Every heuristic tuning constant of the LP engine, carried on LpSolveContext so lab sweeps can override individual
// values via .copy(...) without touching defaults or adding public options. Float margin defaults live in
// `FloatLpMargins.kt` so they can be read beside the engine tolerances.
@Suppress("LongParameterList")
internal data class LpEngineTuning(
    // Restarts one float simplex solve may take; exceeding stops with LpFloatTermination.NUMERICAL.
    val maxSimplexRestarts: Int = 4,
    // Updates folded into the basis before it is rebuilt; bounds fill and rounding drift.
    val defaultRefactorUpdateLimit: Int = 64,
    // Relative residual tolerance triggering adaptive basis refactorization (default in `FloatLpMargins.kt`).
    val refactorRelativeResidualTolerance: Double = DEFAULT_REFACTOR_RELATIVE_RESIDUAL_TOLERANCE,
    // Primal phases: blandStallBase activates Bland anti-cycling pivot order on stalls; refresh intervals clear
    // carried basic values or duals and recompute from basis factors.
    val blandStallBase: Int = 50,
    val primalValueRefreshInterval: Int = 8,
    val primalDualRefreshInterval: Int = 8,
    // Dual phase: stall threshold triggers cost perturbation (relieved on non-degenerate steps); theorySampleLimit
    // caps zero-objective entering candidates probed for minimum bound support.
    val dualStallThreshold: Int = 48,
    val dualStallRelief: Int = 4,
    val theorySampleLimit: Int = 8,
    // Dual pricing. A Devex weight below devexWeightThreshold of the computed pivotal-row norm is corrected. The
    // steepest-edge constants decide when dense weight solves switch the pricing to Devex. Models with fewer rows
    // than minIndexedLeavingRows use a dense scan instead of the indexed leaving heap.
    val devexWeightThreshold: Double = 0.25,
    val dseMinWeight: Double = DEFAULT_DSE_MIN_WEIGHT,
    val dseMinAdaptiveRows: Int = 32,
    val dseMaxDensity: Double = 0.08,
    val dseDenseSwitchCount: Int = 6,
    val minIndexedLeavingRows: Int = 64,
    // Minimum relative pivot ratio in triangular crash basis construction (default in `FloatLpMargins.kt`).
    val minCrashPivotRatio: Double = DEFAULT_MIN_CRASH_PIVOT_RATIO,
    // Artificial bounds of the dual phase: clamp initial box to [artificialBoundFloor, artificialBoundCeiling] and
    // multiply seated bounds by artificialBoundWidening on each widening pass.
    val artificialBoundFactor: Double = 1e3,
    val artificialBoundFloor: Double = 1e6,
    val artificialBoundCeiling: Double = 1e9,
    val artificialBoundWidening: Double = 1e3,
    // Widening rounds before the basis goes to the primal: past 1e15 a seat swamps double precision.
    val maxArtificialWidenings: Int = 2,
    // Maximum cost-perturbation rounds installed during one dual solve; further requests keep current perturbed costs.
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
    // Rational reconstruction. Denominators above reconstructionMaxDenominator are not plausibly what a float was
    // rounded from; convergent denominators grow at least as fast as Fibonacci numbers, passing 2^40 by the 60th.
    // Exceeding either returns null and callers fall back to exact reconstruction, refinement, basis verification,
    // or continuation. reconstructionFloorBits sets the smallest denominator bound `2^k` given to a round.
    val reconstructionMaxDenominator: Long = 1L shl 40,
    val reconstructionMaxTerms: Int = 64,
    val reconstructionFloorBits: Int = 24,
    // Maximum projected matrix cells admitted by open-pivot dual reconstruction; larger blocks return null and fall
    // back to rational vector reconstruction.
    val openPivotMaxCells: Int = 16384,
    // Exact points reconstructed from a float primal, and their repair; exceeding declines with CANDIDATE and falls
    // through to refinement, exact basis verification, and exact continuation.
    val maxPointDenominator: Long = 1L shl 40,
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
    // Global equality rows inspected on the continuous objective column for integral rounding; rows past this cap are
    // skipped (FloatEvidence) or abort the check (MixedDualBound), losing integral objective rounding.
    val maxIntegralObjectiveRows: Int = 8,
    // Mixed dual-bound deduction meter and repair caps: exceeding work, allocation, or scalar bits aborts mixed dual
    // deduction with LpProjectionStop; exceeding repair attempts returns null from endpoint repair.
    val mixedCertificateMaxWork: Long = 250_000L,
    val mixedCertificateMaxAllocation: Long = 16L * 1024L * 1024L,
    val mixedCertificateMaxScalarBits: Int = 128,
    val mixedEndpointMaxRepairs: Int = 8,
    // Minimum tableau-cut violation score (default in `FloatLpMargins.kt`) and largest candidate divisors evaluated
    // per tableau row for optional GMI/MIR cut generation; smaller divisors are skipped.
    val tableauMinViolation: Double = DEFAULT_TABLEAU_MIN_VIOLATION,
    val maxTableauCutDivisors: Int = 32,
    // Retained component deductions: exceeding cache bytes skips caching and recomputes on miss; excess unadmitted
    // blocks are packed into block-diagonal groups.
    val maxComponentDeductionCacheBytes: Long = 8L * 1024L * 1024L,
    val maxUnadmittedComponentOwners: Int = 128,
) {
    init {
        validateSimplex()
        validateCertificationAndComponents()
    }

    internal val reconstructionFloor: BigInt get() = BIG_ONE shl reconstructionFloorBits

    private fun validateSimplex() {
        require(maxSimplexRestarts >= 0) { "maxSimplexRestarts must be non-negative" }
        require(defaultRefactorUpdateLimit >= 1) { "defaultRefactorUpdateLimit must be positive" }
        require(refactorRelativeResidualTolerance.isFinite() && refactorRelativeResidualTolerance > 0.0) {
            "refactorRelativeResidualTolerance must be positive"
        }
        require(blandStallBase >= 0) { "blandStallBase must be non-negative" }
        require(primalValueRefreshInterval >= 1) { "primalValueRefreshInterval must be positive" }
        require(primalDualRefreshInterval >= 1) { "primalDualRefreshInterval must be positive" }
        require(dualStallThreshold >= 1) { "dualStallThreshold must be positive" }
        require(dualStallRelief >= 0) { "dualStallRelief must be non-negative" }
        require(theorySampleLimit >= 1) { "theorySampleLimit must be positive" }
        require(devexWeightThreshold.isFinite() && devexWeightThreshold > 0.0 && devexWeightThreshold <= 1.0) {
            "devexWeightThreshold must be in (0, 1]"
        }
        require(dseMinWeight.isFinite() && dseMinWeight > 0.0) { "dseMinWeight must be positive" }
        require(dseMinAdaptiveRows >= 1) { "dseMinAdaptiveRows must be positive" }
        require(dseMaxDensity.isFinite() && dseMaxDensity > 0.0 && dseMaxDensity <= 1.0) {
            "dseMaxDensity must be in (0, 1]"
        }
        require(dseDenseSwitchCount >= 1) { "dseDenseSwitchCount must be positive" }
        require(minIndexedLeavingRows >= 1) { "minIndexedLeavingRows must be positive" }
        require(minCrashPivotRatio.isFinite() && minCrashPivotRatio > 0.0 && minCrashPivotRatio <= 1.0) {
            "minCrashPivotRatio must be in (0, 1]"
        }
        require(artificialBoundFactor.isFinite() && artificialBoundFactor > 0.0) {
            "artificialBoundFactor must be positive"
        }
        require(artificialBoundFloor.isFinite() && artificialBoundFloor > 0.0) {
            "artificialBoundFloor must be positive"
        }
        require(artificialBoundCeiling.isFinite() && artificialBoundCeiling > 0.0) {
            "artificialBoundCeiling must be positive"
        }
        require(artificialBoundWidening.isFinite() && artificialBoundWidening > 1.0) {
            "artificialBoundWidening must be greater than 1"
        }
        require(maxArtificialWidenings >= 0) { "maxArtificialWidenings must be non-negative" }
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
        require(reconstructionMaxTerms >= 1) { "reconstructionMaxTerms must be positive" }
        require(reconstructionFloorBits in 1..60) { "reconstructionFloorBits must be in [1, 60]" }
        require(openPivotMaxCells >= 0) { "openPivotMaxCells must be non-negative" }
        require(maxPointDenominator >= 1L) { "maxPointDenominator must be positive" }
        require(maxPointRepairs >= 0) { "maxPointRepairs must be non-negative" }
        require(maxPointRepairCandidates >= 0) { "maxPointRepairCandidates must be non-negative" }
        require(sparsePointRecoveryMinRows >= 0) { "sparsePointRecoveryMinRows must be non-negative" }
        require(defaultDualScaleBits in 0..MAX_DUAL_SCALE_BITS) {
            "defaultDualScaleBits must be in [0, $MAX_DUAL_SCALE_BITS]"
        }
        require(maxExactFarkasFolds >= 0) { "maxExactFarkasFolds must be non-negative" }
        require(maxIntegralObjectiveRows >= 0) { "maxIntegralObjectiveRows must be non-negative" }
        require(mixedCertificateMaxWork >= 0L) { "mixedCertificateMaxWork must be non-negative" }
        require(mixedCertificateMaxAllocation >= 0L) { "mixedCertificateMaxAllocation must be non-negative" }
        require(mixedCertificateMaxScalarBits >= 1) { "mixedCertificateMaxScalarBits must be positive" }
        require(mixedEndpointMaxRepairs >= 0) { "mixedEndpointMaxRepairs must be non-negative" }
        require(tableauMinViolation.isFinite() && tableauMinViolation > 0.0) { "tableauMinViolation must be positive" }
        require(maxTableauCutDivisors >= 0) { "maxTableauCutDivisors must be non-negative" }
        require(maxComponentDeductionCacheBytes >= 0L) { "maxComponentDeductionCacheBytes must be non-negative" }
        require(maxUnadmittedComponentOwners >= 1) { "maxUnadmittedComponentOwners must be positive" }
    }

    companion object {
        val DEFAULT = LpEngineTuning()
    }
}
