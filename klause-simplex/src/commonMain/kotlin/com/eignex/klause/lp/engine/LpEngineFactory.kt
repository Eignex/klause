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
class SolverRequest(
    val model: LpModel,
    val cancellation: ExecutionControl,
    val workLimit: Long,
    val pricing: LpPricingOptions,
    val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    val iterationLimit: Int = 0,
    val trackDegeneracy: Boolean = false,
    val refactorUpdateLimit: Int = LpEngineTuning.DEFAULT.defaultRefactorUpdateLimit,
)

@InternalKlauseApi
interface LpEngineFactory {
    fun newGeneralSolver(request: SolverRequest): LpSolver

    fun newComponentSolver(
        request: SolverRequest,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
    ): RetainedComponentLpSolverCapability

    fun newTableauSolver(request: SolverRequest): TableauCutSolver
    fun newPersistentSolver(request: SolverRequest): PersistentLpSolver
}

@InternalKlauseApi
fun LpEngineFactory.withTuning(
    tuning: LpEngineTuning,
    numericalMode: Boolean = false,
): LpEngineFactory = when {
    tuning == LpEngineTuning.DEFAULT && !numericalMode -> this
    this is ScalingLpEngineFactory && tuning == this.tuning && numericalMode == this.numericalMode -> this
    this === ProductionLpEngineFactory || this is ScalingLpEngineFactory ->
        ScalingLpEngineFactory(tuning, numericalMode)
    else -> this
}

@InternalKlauseApi
object ProductionLpEngineFactory : LpEngineFactory by ScalingLpEngineFactory(), LpScalarAdoptionFactory

private val exactScaling = LpScalingOptions()
private val numericalScaling = LpScalingOptions(numericalMode = true)

private class ScalingLpEngineFactory(
    val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val numericalMode: Boolean = false,
) : LpEngineFactory, LpScalarAdoptionFactory {
    override fun newGeneralSolver(request: SolverRequest): LpSolver = newTableauSolver(request)

    override fun newComponentSolver(
        request: SolverRequest,
        parts: List<LpNeighborhood>,
        solvers: List<LpSolver>,
        isolated: IntArray,
        numericalDeductions: Boolean,
    ): RetainedComponentLpSolverCapability = ComponentLpSolver(
        request.model, parts, solvers, isolated, numericalDeductions, request.feasibilityTolerance, tuning,
        if (request.workLimit > 0L) LpFloatAllowance(request.workLimit, 0) else null,
    )

    override fun newTableauSolver(request: SolverRequest): TableauCutSolver =
        request.simplex(tuning.defaultRefactorUpdateLimit)

    override fun newPersistentSolver(request: SolverRequest): PersistentLpSolver =
        request.simplex(request.refactorUpdateLimit)

    private fun SolverRequest.simplex(updateLimit: Int): RevisedSimplex {
        val numerical = numericalMode || pricing.numericalMode
        return RevisedSimplex(
            model, cancellation, updateLimit, iterationLimit, workLimit, trackDegeneracy, pricing = pricing,
            scalingOptions = if (numerical) numericalScaling else exactScaling,
            feasibilityTolerance = feasibilityTolerance,
            tuning = tuning,
            numericalMode = numerical,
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

    fun publishTo(observer: (LpQueryObservation) -> Unit) {
        try {
            observer(this)
        } finally {
            view = null
        }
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
