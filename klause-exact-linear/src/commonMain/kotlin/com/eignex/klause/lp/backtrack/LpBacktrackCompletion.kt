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
import com.eignex.klause.lp.primal.snapshotDiscreteAssignment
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
    ResidualRealCompletion(request, solveContext, lpTuning, realArithmetic)
}

private fun satisfactionEngine(
    problem: Problem,
    params: BacktrackParams,
    sink: SolveStatsSink?,
    solveContext: LpSolveContext,
    tuning: LpTuning,
    cancellation: ExecutionControl,
    residual: Boolean,
) = LpEngine(
    problem,
    LinearObjective(intCoefficients = LongArray(problem.numIntVars)),
    LpParams(
        lpPlan = if (residual) params.lpPlan.copy(bounding = true, learn = true, realResidual = true)
        else params.lpPlan,
        lpConfig = params.lpConfig,
        cancellation = cancellation,
        solveBudgetMillis = params.solveBudgetMillis,
        randomSeed = params.randomSeed,
    ).withTuning(tuning),
    sink ?: SolveStatsSink(backend = "backtrack"),
    solveContext,
    feasibilityOnly = !residual,
)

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
    val engine = satisfactionEngine(request.problem, params, request.sink, solveContext, lpTuning, cancellation,
        residual = false)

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

private class ResidualRealCompletion(
    request: BacktrackCompletionRequest,
    private val solveContext: LpSolveContext,
    lpTuning: LpTuning,
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
) : BacktrackCompletion, SearchComponent, BacktrackSearchResource {
    private val problem = request.problem
    private val cp = request.cp
    private val cancellation = request.cancellation
    private val slice = request.slice
    private val toleranceCheck = request.params.toleranceCheck

    // Under a tolerance a leaf completes only at a float point acceptance admits; exact completion runs only where
    // acceptance reads the source exactly.
    private val floatCompletion = toleranceCheck.permitsToleranceOptimum()
    private val choiceLeaf = problem.requiresRealCompletionSearch()
    private val absCompletion = if (choiceLeaf && !floatCompletion && !solveContext.numericalDeductions)
        AbsRealCompletion(problem) else null
    private var absWork = 0L
    private val engine = satisfactionEngine(problem, request.params, request.sink, solveContext, lpTuning,
        cancellation, residual = true)
    private var completed: Sample? = null
    private var pending: WorkCursor<ComponentCheck>? = null

    override val searchResource: BacktrackSearchResource get() = this

    override fun addTo(components: MutableList<SearchComponent>) {
        components += this
    }

    override fun resetQuery() = retract(0)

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
        val discrete = snapshotDiscreteAssignment(cp.session, problem)
        val floatChoice = choiceLeaf && toleranceCheck != null
        val result = if (absCompletion != null) {
            absCompletion.checkedLeaf(discrete, context.executionControls.cancellation, solveContext, realArithmetic,
                context.executionControls) { absWork += it } ?: return ComponentCheck.Indeterminate
        } else {
            // Refusal of the relaxed point leaves the choices open. Only a refutation excludes them all.
            if (choiceLeaf && toleranceCheck != null) {
                await(engine.openLeafFloatCompletion(cp.session, toleranceCheck, discrete))?.let {
                    completed = it
                    return ComponentCheck.Feasible
                }
                if (context.cancelled()) return ComponentCheck.Indeterminate
            }
            await(engine.openLeafCertify(cp.session, toleranceCheck, discrete))
        }
        if (result.verdict == LpVerdict.INFEASIBLE) return ComponentCheck.Infeasible()
        if (absCompletion == null && floatChoice &&
            (result.verdict != LpVerdict.FEASIBLE || !result.toleranceCompletion)
        ) return ComponentCheck.Indeterminate
        if (!result.hasPoint) return ComponentCheck.Indeterminate
        val sample = discrete.copy(reals = result.reals, exactReals = result.exactReals)
        if (absCompletion == null && !floatChoice) {
            val tolerated = result.toleranceCompletion && toleranceCheck?.invoke(sample) == true
            if ((problem as? BakedProblem)?.factorProjections?.requiresRealSourceCheck == true && !tolerated &&
                verifyRealCoordinates(problem, sample, realArithmetic = realArithmetic) !is Verification.Accepted
            ) return ComponentCheck.Indeterminate
        }
        completed = sample
        return ComponentCheck.Feasible
    }

    override fun retract(decisionLevel: Int) {
        val cursor = pending
        pending = null
        cursor?.close()
        completed = null
    }

    override fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample = requireNotNull(completed)

    override fun updateSink(sink: SolveStatsSink?) {
        if (sink != null) engine.sink = sink
    }

    override fun releasePersistentSolvers() = release(engine::releasePersistentSolvers)

    override fun totalSolveWork(): Long = engine.totalSolveWork() + absWork

    override fun close() = release(engine::close)

    private fun release(releaseEngine: () -> Unit) = runAll({ retract(0) }, releaseEngine)
}
