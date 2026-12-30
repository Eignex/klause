package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import kotlin.jvm.JvmOverloads

internal data class LpPricingOptions @JvmOverloads constructor(
    val tieSeed: Long = 0L,
    val basisEntryLimit: Long = Long.MAX_VALUE,
    val basisWorkLimit: Long = Long.MAX_VALUE,
    val crashViolatedLogicals: Boolean = false,
    val numericalMode: Boolean = false,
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
        queryAllowance: LpFloatAllowance? = null,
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

internal fun LpEngineFactory.withTuning(
    tuning: LpEngineTuning,
    numericalMode: Boolean = false,
): LpEngineFactory = when {
    tuning == LpEngineTuning.DEFAULT && !numericalMode -> this
    this === ProductionLpEngineFactory ->
        ScalingLpEngineFactory(LpScalingOptions(numericalMode = numericalMode), tuning, numericalMode)
    this is ScalingLpEngineFactory ->
        if (tuning == this.tuning && numericalMode == this.numericalMode &&
            scalingOptions.numericalMode == numericalMode
        ) this else ScalingLpEngineFactory(
            scalingOptions.copy(numericalMode = numericalMode), tuning, numericalMode,
        )
    else -> this
}

internal object ProductionLpEngineFactory : LpEngineFactory by ScalingLpEngineFactory(LpScalingOptions()),
    LpScalarForkFactory, LpScalarAdoptionFactory

private class ScalingLpEngineFactory(
    val scalingOptions: LpScalingOptions,
    val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val numericalMode: Boolean = scalingOptions.numericalMode,
) : LpEngineFactory,
    LpScalarForkFactory,
    LpScalarAdoptionFactory {
    override fun newGeneralSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): LpSolver = newTableauSolver(
        model, cancellation, iterationLimit = 0, workLimit, trackDegeneracy = false, pricing, feasibilityTolerance,
    )

    override fun newComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
        feasibilityTolerance: Double,
        queryAllowance: LpFloatAllowance?,
    ): RetainedComponentLpSolverCapability =
        ComponentLpSolver(model, parts, solvers, isolated, numericalDeductions, feasibilityTolerance, tuning).also {
            it.queryAllowance = queryAllowance
        }

    override fun newTableauSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): TableauCutSolver = newPersistentSolver(
        model, cancellation, tuning.defaultRefactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
        feasibilityTolerance,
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
    ): RevisedSimplex {
        val effectiveNumerical = numericalMode || pricing.numericalMode
        return RevisedSimplex(
            model,
            cancellation,
            refactorUpdateLimit = refactorUpdateLimit,
            iterationLimit = iterationLimit,
            workLimit = workLimit,
            trackDegeneracy = trackDegeneracy,
            pricing = pricing,
            scalingOptions = scalingOptions.copy(numericalMode = effectiveNumerical),
            feasibilityTolerance = feasibilityTolerance,
            tuning = tuning,
            numericalMode = effectiveNumerical,
        )
    }
}

// The model belongs to the synchronous callback's query; callers must not retain it past callback return.
internal class LpQueryObservation(
    model: LpModel,
    val workLimit: Long,
    val pricing: LpPricingOptions,
    val componentSplit: Boolean,
) {
    private var view: LpModel? = model
    val model: LpModel get() = checkNotNull(view) { "LP query observation is outside its callback" }

    fun release() {
        view = null
    }
}

// Per-solve or per-consumer LP dependencies. Production callers share no mutable override.
internal data class LpSolveContext(
    val engineFactory: LpEngineFactory = ProductionLpEngineFactory,
    val certificationPolicy: LpCertificationPolicy = ProductionLpCertificationPolicy,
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
    val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    val tunedEngineFactory: LpEngineFactory
        get() = if (tuning == LpEngineTuning.DEFAULT && !numericalDeductions) {
            engineFactory
        } else {
            engineFactory.withTuning(tuning, numericalDeductions)
        }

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

        // Bench profiles look up the form without optional arguments by reflection.
        @JvmOverloads
        fun finite(
            numerical: Boolean,
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
        ): LpSolveContext = if (numerical) {
            LpSolveContext(
                numericalDeductions = true,
                feasibilityTolerance = simplexToleranceFor(feasibilityTolerance),
                tuning = tuning,
            )
        } else if (tuning == LpEngineTuning.DEFAULT) {
            Production
        } else {
            Production.copy(tuning = tuning)
        }
    }
}
