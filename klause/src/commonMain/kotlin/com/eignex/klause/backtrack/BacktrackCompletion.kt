package com.eignex.klause.backtrack

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.harvestRootRelaxation
import com.eignex.klause.lp.bounding.shaveVariableBounds
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.completedSearchSample
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.workScheduled
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal interface LpSearchResource : AutoCloseable {
    fun releasePersistentSolvers()

    fun totalSolveWork(): Long
}

internal sealed interface BacktrackCompletion {
    val lpResource: LpSearchResource? get() = null

    fun addTo(components: MutableList<SearchComponent>)

    fun sample(model: com.eignex.klause.solver.search.AssembledSearchModel, cp: CpSearchComponent): Sample

    fun resetQuery() = Unit

    fun updateSink(sink: SolveStatsSink?) = Unit

    data object Discrete : BacktrackCompletion {
        override fun addTo(components: MutableList<SearchComponent>) = Unit

        override fun sample(
            model: com.eignex.klause.solver.search.AssembledSearchModel,
            cp: CpSearchComponent,
        ): Sample = model.valueOf(completedSearchSample) ?: checkNotNull(model.valueOf(cp.assignmentKey))
    }

    private class ResidualReal(private val component: ResidualRealComponent) : BacktrackCompletion {
        override val lpResource: LpSearchResource get() = component

        override fun addTo(components: MutableList<SearchComponent>) {
            components += component
        }

        override fun sample(
            model: com.eignex.klause.solver.search.AssembledSearchModel,
            cp: CpSearchComponent,
        ): Sample = component.sample()

        override fun resetQuery() = component.retract(0)

        override fun updateSink(sink: SolveStatsSink?) = component.updateSink(sink)
    }

    companion object {
        fun of(
            problem: Problem,
            cp: CpSearchComponent,
            params: BacktrackParams,
            sink: SolveStatsSink?,
            solveContext: LpSolveContext,
            cancellation: ExecutionControl = params.cancellation,
            slice: TraversalSlice? = null,
        ): BacktrackCompletion = if (problem.numRealVars == 0) {
            Discrete
        } else {
            ResidualReal(ResidualRealComponent(problem, cp, params, sink, solveContext, cancellation, slice))
        }
    }
}

// The LP relaxation on the satisfaction path: an infeasible relaxation refutes its node whatever the objective.
// The engine gets a zero objective, so its bound arms never prune; root cut harvesting, hull pruning and
// variable shaving are objective-independent.
internal class LpFeasibilityComponent(
    problem: Problem,
    private val cp: CpSearchComponent,
    private val params: BacktrackParams,
    sink: SolveStatsSink?,
    solveContext: LpSolveContext,
) : LpSearchResource {
    private var preparationToken: ExecutionControl? = null
    private val cancellation = cancelledWhen(
        { params.cancellation.deadline() }, { params.cancellation.workScheduled() },
        { params.cancellation.stopPolling },
    ) {
        params.cancellation() || preparationToken?.invoke() == true
    }
    val engine = LpEngine(
        problem,
        LinearObjective(intCoefficients = LongArray(problem.numIntVars)),
        LpParams(
            lpPlan = params.lpPlan,
            lpConfig = params.lpConfig,
            cancellation = cancellation,
            solveBudgetMillis = params.solveBudgetMillis,
            randomSeed = params.randomSeed,
            zeroObjectivePricing = params.zeroObjectivePricing,
        ),
        sink ?: SolveStatsSink(backend = "backtrack"),
        solveContext,
        feasibilityOnly = true,
    )

    val component: SearchComponent = engine.propagator.also { engine.cpAdapter.attach(cp.session, feasibility = false) }

    val preparesRoot: Boolean
        get() {
            val plan = engine.params.lpPlan
            return plan.variableShaving ||
                (plan.rootCutHarvest && (engine.lpSeparators.isNotEmpty() || plan.gomoryEnabled || plan.mirEnabled))
        }

    fun prepareRoot(): Boolean {
        val plan = engine.params.lpPlan
        val remaining = params.cancellation.deadline()?.let {
            (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds
        } ?: params.solveBudgetMillis
        val millis = remaining?.let { minOf((it * plan.rootBudgetFraction).toLong(), plan.rootBudgetMillis) }
            ?: plan.rootBudgetMillis
        val before = engine.totalSolveWork()
        val token = params.cancellation or ExecutionControl {
            (plan.rootMaxWork > 0L && engine.totalSolveWork() - before >= plan.rootMaxWork) ||
                engine.lpWorkAllowanceSpent()
        } or if (plan.rootBudgetFraction > 0.0 && !params.cancellation.workScheduled()) {
            ExecutionControl.after(millis.coerceAtLeast(0L).milliseconds)
        } else {
            ExecutionControl.Never
        }
        preparationToken = token
        try {
            engine.harvestRootRelaxation(token)
            if (plan.variableShaving) {
                for (bound in engine.shaveVariableBounds(token)) {
                    if (cp.session.implyIntAtLeast(bound.varId, bound.lo) is PropagationResult.Unsat ||
                        cp.session.implyIntAtMost(bound.varId, bound.hi) is PropagationResult.Unsat
                    ) return true
                }
            }
            return false
        } finally {
            preparationToken = null
            engine.cpAdapter.reset()
        }
    }

    fun updateSink(sink: SolveStatsSink?) {
        if (sink != null) engine.sink = sink
    }

    override fun releasePersistentSolvers() = engine.releasePersistentSolvers()

    override fun totalSolveWork(): Long = engine.totalSolveWork()

    override fun close() = engine.close()
}

private class ResidualRealComponent(
    private val problem: Problem,
    private val cp: CpSearchComponent,
    params: BacktrackParams,
    sink: SolveStatsSink?,
    solveContext: LpSolveContext,
    private val cancellation: ExecutionControl,
    private val slice: TraversalSlice?,
) : SearchComponent,
    LpSearchResource {
    private val toleranceCheck = params.toleranceCheck

    // Under a tolerance a leaf completes only at a float point acceptance admits; exact completion runs only where
    // acceptance reads the source exactly.
    private val floatCompletion = toleranceCheck.permitsToleranceOptimum()
    private val choiceLeaf = problem.requiresRealCompletionSearch()
    private val absCompletion = if (choiceLeaf && !floatCompletion && !solveContext.numericalDeductions)
        AbsRealCompletion(problem) else null
    private val solveContext = solveContext
    private var absWork = 0L
    private val engine = LpEngine(
        problem,
        LinearObjective(intCoefficients = LongArray(problem.numIntVars)),
        LpParams(
            lpPlan = params.lpPlan.copy(bounding = true, learn = true, realResidual = true),
            lpConfig = params.lpConfig,
            cancellation = cancellation,
            solveBudgetMillis = params.solveBudgetMillis,
            randomSeed = params.randomSeed,
            zeroObjectivePricing = params.zeroObjectivePricing,
        ),
        sink ?: SolveStatsSink(backend = "backtrack"),
        solveContext,
    )
    private var completed: Sample? = null
    private var pending: LpSolveCursor<ComponentCheck>? = null

    private fun discrete(): Sample = Sample(BooleanArray(problem.numBoolVars) { cp.session.boolValue(it) ?: false },
        LongArray(problem.numIntVars) { cp.session.intDomain(it).min })

    override fun check(context: SearchContext): ComponentCheck {
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val cursor = pending ?: LpSolveCursor { checkLeaf(context) }.also { pending = it }
        val allowance = slice?.remainingLpWork?.invoke()
        if (allowance == 0L) return ComponentCheck.Paused
        return when (val step = cursor.advance(allowance ?: 0L, { allowance == null && context.cancelled() })) {
            LpSolveStep.Paused -> ComponentCheck.Paused
            is LpSolveStep.Completed -> {
                pending = null
                cursor.close()
                if (cancellation()) ComponentCheck.Indeterminate else step.value
            }
        }
    }

    private suspend fun LpSolveCursor<ComponentCheck>.checkLeaf(context: SearchContext): ComponentCheck {
        completed = null
        if (context.cancelled()) return ComponentCheck.Indeterminate
        absCompletion?.let { return exactChoiceLeaf(it, context) }
        if (choiceLeaf && toleranceCheck != null) return floatChoiceLeaf(toleranceCheck, context)
        val result = await(engine.openLeafCertify(cp.session, toleranceCheck))
        return when (result.verdict) {
            LpVerdict.FEASIBLE,
            LpVerdict.ATTAINED_OPTIMUM,
            LpVerdict.TOLERANCE_OPTIMUM,
            LpVerdict.UNBOUNDED,
            -> {
                val sample = Sample(
                    BooleanArray(problem.numBoolVars) { cp.session.boolValue(it) ?: false },
                    LongArray(problem.numIntVars) { cp.session.intDomain(it).min },
                    result.reals,
                    result.exactReals,
                )
                val tolerated = result.toleranceCompletion && toleranceCheck?.invoke(sample) == true
                if ((problem as? BakedProblem)?.factorProjections?.requiresRealSourceCheck == true && !tolerated &&
                    verifyRealCoordinates(problem, sample) !is Verification.Accepted
                ) ComponentCheck.Indeterminate
                else ComponentCheck.Feasible.also { completed = sample }
            }

            LpVerdict.INFEASIBLE -> ComponentCheck.Infeasible()
            LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> ComponentCheck.Indeterminate
        }
    }

    // A choice the relaxation states as one closed region leaves its float point undecided when acceptance refuses it,
    // while a refutation of that region refutes every choice.
    private suspend fun LpSolveCursor<ComponentCheck>.floatChoiceLeaf(
        check: (Sample) -> Boolean,
        context: SearchContext,
    ): ComponentCheck {
        await(engine.openLeafFloatCompletion(cp.session, check))?.let { sample ->
            completed = sample
            return ComponentCheck.Feasible
        }
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val result = await(engine.openLeafCertify(cp.session, check))
        return when {
            result.verdict == LpVerdict.INFEASIBLE -> ComponentCheck.Infeasible()
            result.verdict == LpVerdict.FEASIBLE && result.toleranceCompletion -> {
                completed = discrete().copy(reals = result.reals)
                ComponentCheck.Feasible
            }
            else -> ComponentCheck.Indeterminate
        }
    }

    private fun exactChoiceLeaf(completion: AbsRealCompletion, context: SearchContext): ComponentCheck {
        val discrete = discrete()
        val stop = context.executionControls.cancellation
        val checked = completion.complete(discrete, stop, context.executionControls, solveContext)
        absWork += checked.work
        return when (val result = checked.result) {
            AbsRealCompletion.Result.Refuted -> ComponentCheck.Infeasible()
            AbsRealCompletion.Result.Undecided -> ComponentCheck.Indeterminate
            is AbsRealCompletion.Result.Witness -> discrete.copy(
                reals = DoubleArray(result.reals.size) { result.reals[it].toDouble() }, exactReals = result.reals,
            ).takeIf { verifyRealCoordinates(problem, it, stop) is Verification.Accepted }
                ?.let { sample -> ComponentCheck.Feasible.also { completed = sample } }
                ?: ComponentCheck.Indeterminate
        }
    }

    override fun retract(decisionLevel: Int) {
        val cursor = pending
        pending = null
        cursor?.close()
        completed = null
    }

    fun sample(): Sample = requireNotNull(completed)

    fun updateSink(sink: SolveStatsSink?) {
        if (sink != null) engine.sink = sink
    }

    override fun releasePersistentSolvers() = release(engine::releasePersistentSolvers)

    override fun totalSolveWork(): Long = engine.totalSolveWork() + absWork

    override fun close() = release(engine::close)

    @Suppress("TooGenericExceptionCaught") // cursor and engine cleanup must preserve the primary failure
    private fun release(releaseEngine: () -> Unit) {
        var failure: Throwable? = null
        try {
            retract(0)
        } catch (cleanup: Throwable) {
            failure = cleanup
        }
        try {
            releaseEngine()
        } catch (cleanup: Throwable) {
            if (failure == null) failure = cleanup else if (failure !== cleanup) failure.addSuppressed(cleanup)
        }
        failure?.let { throw it }
    }
}
