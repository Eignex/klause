package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl

/** Entering-column policy for feasibility solves with an exactly zero objective. */
enum class LpZeroObjectivePricing {
    /** Select the finishing candidate with the largest pivot magnitude. */
    LARGEST_PIVOT,

    /** Prefer fewer disturbed non-free basics, then source-column sparsity and seeded ties. */
    MIN_BOUND_SUPPORT,
}

// Nonzero objectives ignore `zeroObjective`.
internal data class LpPricingOptions(
    val zeroObjective: LpZeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
    val tieSeed: Long = 0L,
    val basisEntryLimit: Long = Long.MAX_VALUE,
    val basisWorkLimit: Long = Long.MAX_VALUE,
    val crashViolatedLogicals: Boolean = false,
)

// Each `workLimit` bounds one solve in `LpWork` operations; 0 leaves it unbounded.
internal interface LpEngineFactory {
    fun newGeneralSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ): LpSolver

    fun newComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean = false,
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ): ComponentLpSolverCapability

    fun newRetainedComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean = false,
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ): RetainedComponentLpSolverCapability

    fun newTableauSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ): TableauCutSolver

    fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ): PersistentLpSolver
}

internal object ProductionLpEngineFactory : LpEngineFactory by ScalingLpEngineFactory(LpScalingOptions()),
    LpScalarForkFactory, LpScalarAdoptionFactory

// For callers comparing against or recovering with the unscaled float view.
internal object UnscaledLpEngineFactory : LpEngineFactory by ScalingLpEngineFactory(LpScalingOptions(enabled = false)),
    LpScalarForkFactory, LpScalarAdoptionFactory

private class ScalingLpEngineFactory(private val scalingOptions: LpScalingOptions) : LpEngineFactory {
    override fun newGeneralSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): LpSolver = RevisedSimplex(
        model,
        cancellation,
        workLimit = workLimit,
        pricing = pricing,
        scalingOptions = scalingOptions,
        feasibilityTolerance = feasibilityTolerance,
    )

    override fun newComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): ComponentLpSolverCapability =
        ComponentLpSolver(model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance)

    override fun newRetainedComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
    ): RetainedComponentLpSolverCapability =
        ComponentLpSolver(model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance)

    override fun newTableauSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): TableauCutSolver = RevisedSimplex(
        model,
        cancellation,
        iterationLimit = iterationLimit,
        workLimit = workLimit,
        trackDegeneracy = trackDegeneracy,
        pricing = pricing,
        scalingOptions = scalingOptions,
        feasibilityTolerance = feasibilityTolerance,
    )

    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver = RevisedSimplex(
        model,
        cancellation,
        refactorUpdateLimit = refactorUpdateLimit,
        iterationLimit = iterationLimit,
        workLimit = workLimit,
        trackDegeneracy = trackDegeneracy,
        pricing = pricing,
        scalingOptions = scalingOptions,
        feasibilityTolerance = feasibilityTolerance,
    )
}

// Per-solve or per-consumer LP dependencies. Production callers share no mutable override.
internal data class LpSolveContext(
    val engineFactory: LpEngineFactory = ProductionLpEngineFactory,
    val certificationPolicy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    val onRefinementBasisVerification: ((ExactBasisMetrics) -> Unit)? = null,
    val sparsePointRecovery: Boolean = false,
    val onQuery: ((LpQueryObservation) -> Unit)? = null,
    // Deductions consume float results within tolerances. The finite pipeline selects this mode from source semantics.
    val numericalDeductions: Boolean = false,
    // Primal feasibility tolerance driving the float simplex and tolerance-coupled LP deductions.
    val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    val refinementLimits: LpRefinementLimits? = null,
    val exactContinuationLimits: ExactContinuationLimits? = null,
    val reconstructionLimits: ReconstructionLimits? = null,
    val basisLimits: ExactBasisLimits = ExactBasisLimits(),
) {
    val continuationLimits get() = exactContinuationLimits ?: ExactContinuationLimits()

    fun refinementLimits(
        work: Long? = null,
        allocation: Long? = null,
    ): LpRefinementLimits = refinementLimits ?: LpRefinementLimits().fundedFor(work, allocation)

    fun reconstructionLimits(
        model: LpModel,
        work: Long? = null,
        allocation: Long? = null,
    ): ReconstructionLimits = reconstructionLimits ?: ReconstructionLimits().sizedFor(model, work, allocation)

    companion object {
        val Production = LpSolveContext()

        fun finite(numerical: Boolean): LpSolveContext = finite(numerical, SIMPLEX_FEASIBILITY_TOLERANCE)

        fun finite(
            numerical: Boolean,
            feasibilityTolerance: Double,
        ): LpSolveContext = if (numerical) {
            LpSolveContext(
                numericalDeductions = true,
                feasibilityTolerance = simplexToleranceFor(feasibilityTolerance),
            )
        } else {
            Production
        }
    }
}
