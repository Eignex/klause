package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackCompletion
import com.eignex.klause.backtrack.BacktrackCompletionRequest
import com.eignex.klause.backtrack.BacktrackFeasibilityRelaxation
import com.eignex.klause.backtrack.BacktrackFeasibilityRequest
import com.eignex.klause.backtrack.BacktrackLeafOutcome
import com.eignex.klause.backtrack.BacktrackLeafRequest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPruneResult
import com.eignex.klause.backtrack.BacktrackRealLeaf
import com.eignex.klause.backtrack.BacktrackSearchResource
import com.eignex.klause.backtrack.RelaxationNogood
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpExactCertifier
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.harvestRootRelaxation
import com.eignex.klause.lp.bounding.lpConfig
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.shaveVariableBounds
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolveObserver
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.RetainedLpSolver
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.snapshotDiscreteAssignment
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.RelaxationDomains
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.runAll
import com.eignex.klause.util.runFinally
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun satisfactionEngine(
    problem: Problem,
    params: BacktrackParams,
    sink: SolveStatsSink?,
    solveContext: LpFloatSolveContext,
    tuning: LpTuning,
    cancellation: ExecutionControl,
    residual: Boolean,
    exactCertifier: LpExactCertifier? = null,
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
    exactCertifier = exactCertifier,
)

// The LP relaxation on the satisfaction path: an infeasible relaxation refutes its node whatever the objective.
// The engine gets a zero objective, so its bound arms never prune; root cut harvesting, hull pruning and
// variable shaving are objective-independent.
internal class LpFeasibilityComponent(
    request: BacktrackFeasibilityRequest,
    solveContext: LpFloatSolveContext,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    exactCertifier: LpExactCertifier? = null,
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
        residual = false, exactCertifier = exactCertifier)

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

private fun openFloatLeafSolve(
    problem: Problem,
    objective: LinearObjective?,
    discrete: Sample,
    solveContext: LpFloatSolveContext,
    pricing: LpPricingOptions,
    cancellation: ExecutionControl,
    toleranceCheck: ((Sample) -> Boolean)?,
    observer: LpSolveObserver?,
    workLimit: Long = 0L,
): WorkCursor<BacktrackLeafOutcome> = WorkCursor {
    if (cancellation()) return@WorkCursor BacktrackLeafOutcome.Indeterminate()
    if (problem.hasEmptyRealDomain()) return@WorkCursor BacktrackLeafOutcome.Infeasible
    val relaxation = try {
        CpToLpRelaxation(problem, objective, projections = null).build(
            object : RelaxationDomains {
                override fun intDomain(varId: Int): IntDomain = discrete.intValue(varId).let { IntDomain(it, it) }
                override fun boolValue(varId: Int): Boolean = discrete.boolValue(varId)
            },
            cancellation = cancellation,
        )
    } catch (_: LpAssemblyCancelled) {
        return@WorkCursor BacktrackLeafOutcome.Indeterminate()
    }
    val allowance = if (workLimit > 0L) LpFloatAllowance(work = workLimit, iterations = 0) else null
    newLpSolver(
        relaxation.model, cancellation, componentSplit = true, factory = solveContext.tunedEngineFactory,
        pricing = pricing, workLimit = workLimit, numericalDeductions = solveContext.numericalDeductions,
        feasibilityTolerance = solveContext.feasibilityTolerance, tuning = solveContext.tuning,
    ).use { solver ->
        val component = solver is ComponentLpSolverCapability
        var reported = LpSolveMetrics()
        val res = runFinally({ observer?.observeSolveProgress(solver.lastMetrics - reported, component, true) }) {
            if (solver !is ResumableLpSolver) {
                if (allowance == null) solver.solve() else (solver as RetainedLpSolver).resolveBounds(allowance)
            } else solver.openSolve(allowance).use { numerical ->
                var step = numerical.advance(shouldPause = { shouldPause(solver.currentWork) })
                while (step is WorkStep.Paused) {
                    val emitted = solver.lastMetrics.copy(warmHits = 0)
                    observer?.observeSolveProgress(emitted - reported, component, false)
                    reported = emitted
                    checkpoint(solver.currentWork)
                    if (cancellation()) return@runFinally null
                    step = numerical.advance(shouldPause = { shouldPause(solver.currentWork) })
                }
                (step as WorkStep.Completed).value
            }
        }
        when {
            cancellation() -> BacktrackLeafOutcome.Indeterminate()
            res == null && solver.lastTermination == LpFloatTermination.INFEASIBLE_CANDIDATE &&
                solveContext.numericalDeductions -> BacktrackLeafOutcome.Infeasible
            res == null -> BacktrackLeafOutcome.Indeterminate()
            else -> {
                val reals = relaxation.floatReals(res.primal, problem)
                val exactReals = if (toleranceCheck != null) null
                else reals.map(BigFraction::ofDouble).filterNotNull().takeIf { it.size == reals.size }
                val completed = discrete.copy(reals = reals, exactReals = exactReals)
                val accepted = if (toleranceCheck != null) toleranceCheck(completed)
                else exactReals != null &&
                    verifyRealCoordinates(problem, completed, cancellation) is Verification.Accepted
                if (accepted) BacktrackLeafOutcome.Completed(reals, exactReals, optimal = res.optimal)
                else BacktrackLeafOutcome.Indeterminate(uncertifiedReals = reals)
            }
        }
    }
}

internal class FloatResidualRealCompletion(
    request: BacktrackCompletionRequest,
    private val solveContext: LpFloatSolveContext,
) : BacktrackCompletion, SearchComponent, BacktrackSearchResource {
    private val problem = request.problem
    private val cp = request.cp
    private val cancellation = request.cancellation
    private val slice = request.slice
    private val pricing = LpPricingOptions(request.params.randomSeed ?: 0L)
    private val toleranceCheck = request.params.toleranceCheck
    private var sink: SolveStatsSink? = request.sink
    private var completed: Sample? = null
    private var pending: WorkCursor<ComponentCheck>? = null

    override val searchResource: BacktrackSearchResource get() = this
    override fun addTo(components: MutableList<SearchComponent>) {
        components += this
    }
    override fun resetQuery() = retract(0)
    override fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample = requireNotNull(completed)
    override fun updateSink(sink: SolveStatsSink?) {
        this.sink = sink
    }
    override fun releasePersistentSolvers() = retract(0)
    override fun totalSolveWork(): Long = 0L
    override fun close() = retract(0)

    override fun retract(decisionLevel: Int) {
        pending?.also { pending = null }?.close()
        completed = null
    }

    override fun check(context: SearchContext): ComponentCheck {
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val cursor = pending ?: WorkCursor { checkLeaf() }.also { pending = it }
        val allowance = slice?.remainingLpWork?.invoke()
        if (allowance == 0L) return ComponentCheck.Paused
        return when (val step = cursor.advance(allowance ?: 0L) { allowance == null && context.cancelled() }) {
            WorkStep.Paused -> ComponentCheck.Paused
            is WorkStep.Completed -> {
                pending = null
                cursor.close()
                if (cancellation()) ComponentCheck.Indeterminate else step.value
            }
        }
    }

    private suspend fun WorkCursor<ComponentCheck>.checkLeaf(): ComponentCheck {
        completed = null
        val discrete = snapshotDiscreteAssignment(cp.session, problem)
        return when (
            val outcome = await(
                openFloatLeafSolve(
                    problem, null, discrete, solveContext, pricing, cancellation,
                    toleranceCheck, sink?.lp?.solveObserver(LpRoute.STANDALONE),
                ),
            )
        ) {
            BacktrackLeafOutcome.Infeasible -> ComponentCheck.Infeasible()
            is BacktrackLeafOutcome.Completed -> {
                completed = discrete.copy(reals = outcome.reals, exactReals = outcome.exactReals)
                ComponentCheck.Feasible
            }
            else -> ComponentCheck.Indeterminate
        }
    }
}

internal class FloatRealLeafCompletion(
    private val request: BacktrackLeafRequest,
    private val solveContext: LpFloatSolveContext,
) : BacktrackRealLeaf {
    private val pricing = LpPricingOptions(request.params.randomSeed ?: 0L)
    private var pendingSolve: WorkCursor<BacktrackLeafOutcome>? = null
    private var pendingResult: BacktrackLeafOutcome? = null

    init {
        request.resources.own(AutoCloseable { abandon() })
    }

    override val work: Long get() = 0L
    override val resourceStop: TerminationReason? get() = null
    override val pending: Boolean get() = pendingSolve != null || pendingResult != null
    override val optimizationPending: Boolean get() = false

    private fun openSolve(sample: Sample, cancellation: ExecutionControl, workLimit: Long = 0L) = openFloatLeafSolve(
        request.problem, request.objective, sample, solveContext, pricing, cancellation,
        request.toleranceCheck(), request.sink.lp.solveObserver(LpRoute.STANDALONE), workLimit,
    )

    override fun complete(sample: Sample, cancellation: ExecutionControl, workLimit: Long): BacktrackLeafOutcome =
        openSolve(sample, cancellation, workLimit).use { cursor ->
            (cursor.advance(workLimit) as? WorkStep.Completed)?.value ?: BacktrackLeafOutcome.Indeterminate()
        }

    override fun search(sample: Sample): BacktrackLeafOutcome? {
        if (!request.pausable) return complete(sample, request.runEndToken())
        pendingResult?.let { return it }
        val cursor = pendingSolve ?: openSolve(sample, request.runEndToken()).also { pendingSolve = it }
        val allowance = request.slice.remainingLpWork()
        if (allowance == 0L) return null
        return when (
            val step = cursor.advance(allowance ?: 0L) { !request.slice.workBounded && request.sliceExpired() }
        ) {
            WorkStep.Paused -> null
            is WorkStep.Completed -> {
                pendingSolve = null
                cursor.close()
                step.value.also { pendingResult = it }
            }
        }
    }

    override fun stoppedAt(outcome: BacktrackLeafOutcome): Boolean = false
    override fun finishLeaf() {
        pendingResult = null
    }
    override fun abandon() {
        val cursor = pendingSolve
        pendingSolve = null
        runAll(::finishLeaf, { cursor?.close() })
    }
    override fun forgetStops() = Unit
    override fun releaseSolvers() = Unit
}
