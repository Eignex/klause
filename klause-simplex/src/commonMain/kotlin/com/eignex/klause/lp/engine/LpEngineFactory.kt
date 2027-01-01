package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import kotlin.jvm.JvmOverloads

@InternalKlauseApi
data class LpPricingOptions @JvmOverloads constructor(
    val tieSeed: Long = 0L,
    val basisEntryLimit: Long = Long.MAX_VALUE,
    val basisWorkLimit: Long = Long.MAX_VALUE,
    val crashViolatedLogicals: Boolean = false,
    val numericalMode: Boolean = false,
)

// Each `workLimit` bounds one solve in `LpWork` operations; 0 leaves it unbounded.
@InternalKlauseApi
interface LpEngineFactory {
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

@InternalKlauseApi
fun LpEngineFactory.withTuning(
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

@InternalKlauseApi
object ProductionLpEngineFactory : LpEngineFactory by ScalingLpEngineFactory(LpScalingOptions()),
    LpScalarAdoptionFactory

private class ScalingLpEngineFactory(
    val scalingOptions: LpScalingOptions,
    val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val numericalMode: Boolean = scalingOptions.numericalMode,
) : LpEngineFactory,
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
@InternalKlauseApi
class LpQueryObservation(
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

// Per-solve float LP dependencies shared by numerical and certified callers.
@InternalKlauseApi
open class LpFloatSolveContext(
    open val engineFactory: LpEngineFactory = ProductionLpEngineFactory,
    open val onQuery: ((LpQueryObservation) -> Unit)? = null,
    // Deductions consume float results within tolerances. The finite pipeline selects this mode from source semantics.
    open val numericalDeductions: Boolean = false,
    // Primal feasibility tolerance driving the float simplex and tolerance-coupled LP deductions.
    open val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    open val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    val tunedEngineFactory: LpEngineFactory
        get() = if (tuning == LpEngineTuning.DEFAULT && !numericalDeductions) {
            engineFactory
        } else {
            engineFactory.withTuning(tuning, numericalDeductions)
        }

    @InternalKlauseApi
    companion object {
        val Production = LpFloatSolveContext()

        fun numerical(
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
        ): LpFloatSolveContext = LpFloatSolveContext(
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(feasibilityTolerance),
            tuning = tuning,
        )
    }
}
