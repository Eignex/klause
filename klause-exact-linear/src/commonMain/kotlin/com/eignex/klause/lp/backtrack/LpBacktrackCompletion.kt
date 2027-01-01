package com.eignex.klause.lp.backtrack

import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackCompletion
import com.eignex.klause.backtrack.BacktrackCompletionRequest
import com.eignex.klause.backtrack.BacktrackFeasibilityRelaxation
import com.eignex.klause.backtrack.BacktrackFeasibilityRequest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPruneResult
import com.eignex.klause.backtrack.BacktrackSearchResource
import com.eignex.klause.backtrack.RelaxationNogood
import com.eignex.klause.backtrack.TraversalSlice
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.harvestRootRelaxation
import com.eignex.klause.lp.bounding.lpConfig
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.shaveVariableBounds
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.requiresRealSourceCheck
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.AbsRealCompletion
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.runAll
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep

internal fun openLpCompletion(
    request: BacktrackCompletionRequest,
    solveContext: LpSolveContext,
    lpTuning: LpTuning,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
): BacktrackCompletion = if (request.problem.numRealVars == 0) {
    BacktrackCompletion.Discrete
} else {
    ResidualRealCompletion(
        ResidualRealComponent(
            request.problem,
            request.cp,
            request.params,
            request.sink,
            solveContext,
            request.cancellation,
            request.slice,
            lpTuning,
            realArithmetic,
        ),
    )
}

private class ResidualRealCompletion(private val component: ResidualRealComponent) : BacktrackCompletion {
    override val searchResource: BacktrackSearchResource get() = component

    override fun addTo(components: MutableList<SearchComponent>) {
        components += component
    }

    override fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample = component.sample()

    override fun resetQuery() = component.retract(0)

    override fun updateSink(sink: SolveStatsSink?) = component.updateSink(sink)
}

// The LP relaxation on the satisfaction path: an infeasible relaxation refutes its node whatever the objective.
// The engine gets a zero objective, so its bound arms never prune; root cut harvesting, hull pruning and
// variable shaving are objective-independent.
internal class LpFeasibilityComponent(
    request: BacktrackFeasibilityRequest,
    solveContext: LpSolveContext,
    lpTuning: LpTuning = LpTuning.DEFAULT,
) : BacktrackFeasibilityRelaxation {
    private val cp = request.cp
    private val params = request.params
    private var activeSink: SolveStatsSink? = request.sink
    private var preparationToken: ExecutionControl? = null
    private val cancellation = cancelledWhen(
        { params.cancellation.deadline() }, { params.cancellation.workScheduled },
        { params.cancellation.stopPolling },
    ) {
        params.cancellation() || preparationToken?.invoke() == true
    }
    val engine = LpEngine(
        request.problem,
        LinearObjective(intCoefficients = LongArray(request.problem.numIntVars)),
        LpParams(
            lpPlan = params.lpPlan,
            lpConfig = params.lpConfig,
            cancellation = cancellation,
            solveBudgetMillis = params.solveBudgetMillis,
            randomSeed = params.randomSeed,
        ).withTuning(lpTuning),
        request.sink ?: SolveStatsSink(backend = "backtrack"),
        solveContext,
        feasibilityOnly = true,
    )

    override val component: SearchComponent =
        engine.propagator.also { engine.cpAdapter.attach(cp.session, feasibility = false) }

    override val preparesRoot: Boolean
        get() {
            val plan = engine.params.lpPlan
            return plan.variableShaving ||
                (plan.rootCutHarvest && (engine.lpSeparators.isNotEmpty() || plan.gomoryEnabled || plan.mirEnabled))
        }

    override fun prepareRoot(): Boolean {
        val plan = engine.params.lpPlan
        val before = engine.totalSolveWork()
        val token = params.cancellation or ExecutionControl {
            engine.rootWorkSpentSince(before) || engine.lpWorkAllowanceSpent()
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

    override fun pruneNode(session: PropagationSession): BacktrackPruneResult {
        if (!engine.pruneNode(session, Double.POSITIVE_INFINITY, -1, true)) {
            return BacktrackPruneResult.Expanded
        }
        val stats = activeSink?.lp
        return BacktrackPruneResult.Pruned(
            backjump = engine.lastBackjump(),
            bound = engine.lastPruneBound,
            onBackjump = { stats?.observeBackjump() },
        )
    }

    override fun drainNogoods(): List<RelaxationNogood> {
        val entries = engine.lpNogoods?.drain() ?: return emptyList()
        if (entries.isEmpty()) return emptyList()
        return entries.map { RelaxationNogood(it.literals, it.registered) }
    }

    override fun discardNogoods() {
        engine.lpNogoods?.drain()
    }

    override fun resetQuery() {
        engine.resetRootBoundSearch()
        engine.resetComponentFragmentEvidence()
    }

    override fun updateSink(sink: SolveStatsSink?) {
        activeSink = sink
        if (sink != null) engine.sink = sink
    }

    override fun releasePersistentSolvers() = engine.releasePersistentSolvers()

    override fun totalSolveWork(): Long = engine.totalSolveWork()

    override fun close() = engine.close()
}

@Suppress("LongParameterList")
private class ResidualRealComponent(
    private val problem: Problem,
    private val cp: CpSearchComponent,
    params: BacktrackParams,
    sink: SolveStatsSink?,
    solveContext: LpSolveContext,
    private val cancellation: ExecutionControl,
    private val slice: TraversalSlice?,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
) : SearchComponent,
    BacktrackSearchResource {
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
        ).withTuning(lpTuning),
        sink ?: SolveStatsSink(backend = "backtrack"),
        solveContext,
    )
    private var completed: Sample? = null
    private var pending: WorkCursor<ComponentCheck>? = null

    private fun discrete(): Sample = Sample(
        BooleanArray(problem.numBoolVars) { cp.session.boolValue(it) ?: false },
        LongArray(problem.numIntVars) { cp.session.intDomain(it).min },
    )

    override fun check(context: SearchContext): ComponentCheck {
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val cursor = pending ?: WorkCursor { checkLeaf(context) }.also { pending = it }
        val allowance = slice?.remainingLpWork?.invoke()
        if (allowance == 0L) return ComponentCheck.Paused
        return when (val step = cursor.advance(allowance ?: 0L, { allowance == null && context.cancelled() })) {
            WorkStep.Paused -> ComponentCheck.Paused
            is WorkStep.Completed -> {
                pending = null
                cursor.close()
                if (cancellation()) ComponentCheck.Indeterminate else step.value
            }
        }
    }

    private suspend fun WorkCursor<ComponentCheck>.checkLeaf(context: SearchContext): ComponentCheck {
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
                val sample = discrete().copy(reals = result.reals, exactReals = result.exactReals)
                val tolerated = result.toleranceCompletion && toleranceCheck?.invoke(sample) == true
                if ((problem as? BakedProblem)?.factorProjections?.requiresRealSourceCheck == true && !tolerated &&
                    verifyRealCoordinates(problem, sample, realArithmetic = realArithmetic) !is Verification.Accepted
                ) ComponentCheck.Indeterminate
                else ComponentCheck.Feasible.also { completed = sample }
            }

            LpVerdict.INFEASIBLE -> ComponentCheck.Infeasible()
            LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> ComponentCheck.Indeterminate
        }
    }

    // A choice the relaxation states as one closed region leaves its float point undecided when acceptance refuses it,
    // while a refutation of that region refutes every choice.
    private suspend fun WorkCursor<ComponentCheck>.floatChoiceLeaf(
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
            is AbsRealCompletion.Result.Witness -> discrete.withExactReals(result.reals)
                .takeIf { verifyRealCoordinates(problem, it, stop, realArithmetic) is Verification.Accepted }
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

    private fun release(releaseEngine: () -> Unit) = runAll({ retract(0) }, releaseEngine)
}
