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

// The work limit applies to one solve. Only persistent owners specify a refactor limit.
@InternalKlauseApi
data class SolverRequest(
    val model: LpModel,
    val cancellation: ExecutionControl = ExecutionControl.Never,
    val workLimit: Long = 0L,
    val pricing: LpPricingOptions = LpPricingOptions(),
    val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    val iterationLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
    val refactorUpdateLimit: Int = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit,
)

@InternalKlauseApi
interface LpEngineFactory {
    fun newGeneralSolver(request: SolverRequest): LpSolver
    fun newTableauSolver(request: SolverRequest): TableauCutSolver
    fun newPersistentSolver(request: SolverRequest): PersistentLpSolver

    fun newComponentSolver(
        model: LpModel,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean = false,
        feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
        queryAllowance: LpFloatAllowance? = null,
    ): RetainedComponentLpSolverCapability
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
    LpScalarForkFactory, LpScalarAdoptionFactory

private class ScalingLpEngineFactory(
    val scalingOptions: LpScalingOptions,
    val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val numericalMode: Boolean = scalingOptions.numericalMode,
) : LpEngineFactory,
    LpScalarForkFactory,
    LpScalarAdoptionFactory {
    override fun newGeneralSolver(request: SolverRequest): LpSolver = newTableauSolver(request)

    override fun newTableauSolver(request: SolverRequest): TableauCutSolver =
        simplex(request, tuning.defaultRefactorUpdateLimit)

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

    override fun newPersistentSolver(request: SolverRequest): PersistentLpSolver =
        simplex(request, request.refactorUpdateLimit)

    private fun simplex(request: SolverRequest, refactorUpdateLimit: Int): RevisedSimplex {
        val effectiveNumerical = numericalMode || request.pricing.numericalMode
        return RevisedSimplex(
            request.model,
            request.cancellation,
            refactorUpdateLimit = refactorUpdateLimit,
            iterationLimit = request.iterationLimit,
            workLimit = request.workLimit,
            trackDegeneracy = request.trackDegeneracy,
            pricing = request.pricing,
            scalingOptions = scalingOptions.copy(numericalMode = effectiveNumerical),
            feasibilityTolerance = request.feasibilityTolerance,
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
        get() = engineFactory.withTuning(tuning, numericalDeductions)

    fun request(
        model: LpModel,
        cancellation: ExecutionControl,
        pricing: LpPricingOptions,
        workLimit: Long = 0L,
        iterationLimit: Int = 0,
        trackDegeneracy: Boolean = false,
        refactorUpdateLimit: Int = tuning.defaultRefactorUpdateLimit,
    ): SolverRequest = SolverRequest(
        model, cancellation, workLimit, pricing.forDeductions(numericalDeductions), feasibilityTolerance,
        iterationLimit, trackDegeneracy, refactorUpdateLimit,
    )

    @InternalKlauseApi
    companion object {
        val Production = LpFloatSolveContext()
    }
}
