package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackBranching
import com.eignex.klause.backtrack.BacktrackCompletion
import com.eignex.klause.backtrack.BacktrackCompletionRequest
import com.eignex.klause.backtrack.BacktrackFeasibilityRelaxation
import com.eignex.klause.backtrack.BacktrackFeasibilityRequest
import com.eignex.klause.backtrack.BacktrackLeafRequest
import com.eignex.klause.backtrack.BacktrackNodePruneRequest
import com.eignex.klause.backtrack.BacktrackOptimizationRelaxation
import com.eignex.klause.backtrack.BacktrackOptimizationRequest
import com.eignex.klause.backtrack.BacktrackPruneResult
import com.eignex.klause.backtrack.BacktrackRealLeaf
import com.eignex.klause.backtrack.BacktrackRelaxationProvider
import com.eignex.klause.backtrack.BacktrackRootHost
import com.eignex.klause.backtrack.BacktrackRootPrimalResult
import com.eignex.klause.backtrack.BacktrackRootRelaxation
import com.eignex.klause.backtrack.RelaxationNogood
import com.eignex.klause.bound.StripEnergyFloor
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpBacktrackExactSupport
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpExactCertifier
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.cutExchange
import com.eignex.klause.lp.bounding.harvestRootRelaxation
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.bounding.lpConfig
import com.eignex.klause.lp.bounding.lpParams
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.observeClaimConsumed
import com.eignex.klause.lp.bounding.rootLpRelaxationBound
import com.eignex.klause.lp.bounding.shaveObjectiveLb
import com.eignex.klause.lp.bounding.shaveVariableBounds
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.lpOrNull
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.math.ceil
import kotlin.time.TimeSource

@InternalKlauseApi
class LpBacktrackRelaxationProvider(
    private val solveContext: LpFloatSolveContext,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val exact: LpBacktrackExactSupport? = null,
) : BacktrackRelaxationProvider {
    override fun openCompletion(request: BacktrackCompletionRequest): BacktrackCompletion = when {
        request.problem.numRealVars == 0 -> BacktrackCompletion.Discrete
        exact != null -> exact.openCompletion(request, lpTuning)
        else -> FloatResidualRealCompletion(request, solveContext)
    }

    override fun openFeasibility(request: BacktrackFeasibilityRequest): BacktrackFeasibilityRelaxation? {
        val params = request.params
        val pureContinuousLeaf = request.problem.numBoolVars == 0 && request.problem.numIntVars == 0 &&
            request.problem.numRealVars > 0 && params.componentFactory == null
        if (pureContinuousLeaf) return null
        if (params.lpConfig == null && params.lpPlan.hasDefaultNumericalSettings()) return null
        return LpFeasibilityComponent(request, solveContext, lpTuning, exact?.createCertifier())
    }

    override fun openRealLeaf(request: BacktrackLeafRequest): BacktrackRealLeaf =
        exact?.openRealLeaf(request) ?: FloatRealLeafCompletion(request, solveContext)

    override fun openOptimization(request: BacktrackOptimizationRequest): BacktrackOptimizationRelaxation =
        LpOptimizationRelaxation(request, solveContext, lpTuning, exact?.createCertifier())

    override fun standaloneWork(sink: SolveStatsSink?): Long = sink?.lpOrNull?.standaloneWork ?: 0L
}

@InternalKlauseApi
class LpOptimizationRelaxation(
    request: BacktrackOptimizationRequest,
    solveContext: LpFloatSolveContext,
    lpTuning: LpTuning,
    exactCertifier: LpExactCertifier? = null,
) : BacktrackOptimizationRelaxation {
    private val problem = request.problem
    private val objective = request.objective
    private val params = request.params
    private val pausable = request.pausable
    private val sink = request.sink
    private val tuning = request.tuning

    private val lpParams = (if (request.pureContinuousLeaf) {
        params.withLp(lpConfig = null, lpPlan = LpPlan()).lpParams()
    } else {
        params.lpParams()
    }).withTuning(lpTuning)

    private val lpEngine = LpEngine(
        problem,
        objective,
        lpParams,
        sink,
        solveContext,
        deferred = true,
        scopedSearch = request.scopedSearch,
        sharedRootLpPoint = request.sharedRootLpPoint,
        nodeWorkAllowance = request.nodeWorkAllowance,
        rootWorkAllowance = request.rootWorkAllowance,
        exactCertifier = exactCertifier,
    )

    private val rootLpDutyCycle = RootLpDutyCycle()
    private var rootBoundHandoffBaseline: Double? = null
    private var rootBoundHandoffFloorCaptured = false

    // The engine records each node's LP solution here; the descent reads it for variable and value order.
    private val lpHints: LpHints? = if (params.lpPlan.branching) {
        LpHints(
            problem.numIntVars,
            problem.numBoolVars,
            observe = sink.lp::observeDirectionalBranch,
            charge = { lpEngine.noteNodeOverhead(it) },
            committed = sink.lp::observeCheckedVariableCommit,
            numericalCheckedHistory = !lpEngine.isLpTree && solveContext.numericalDeductions &&
                problem.numRealVars > 0 && (problem.numIntVars > 0 || problem.numBoolVars > 0),
            feasibilityTolerance = solveContext.feasibilityTolerance,
            tuning = tuning,
        )
    } else {
        null
    }

    init {
        lpEngine.lpHints = lpHints
    }

    override val isBoundingEnabled: Boolean get() = lpEngine.params.lpPlan.bounding
    override val primalPropagationWork: Long get() = lpEngine.primalPropagationWork

    override var heldObjectiveCutoff: Double
        get() = lpEngine.heldObjectiveCutoff
        set(value) {
            lpEngine.heldObjectiveCutoff = value
        }

    override var hasIncumbentSupplier: () -> Boolean
        get() = lpEngine.hasComponentHintIncumbent
        set(value) {
            lpEngine.hasComponentHintIncumbent = value
        }

    override val branching: BacktrackBranching = object : BacktrackBranching {
        override fun onBranch(variable: VarRef) {
            lpHints?.branch(variable)
        }

        override fun onCommit(decision: SearchDecision, depth: Int) {
            lpHints?.commit(decision, depth)
        }

        override fun onRestart() {
            lpHints?.resetHistory()
        }

        override fun pick(session: PropagationSession): VarRef? =
            lpEngine.lpBranchPick(session, lpHints, tuning)

        override fun refineVariable(session: PropagationSession, baseline: VarRef): VarRef =
            lpHints?.pickCheckedHistory(lpEngine, session, baseline) ?: baseline

        override fun orderValues(variable: VarRef, values: Sequence<Long>): Sequence<Long> =
            lpHints?.order(variable, values) ?: values

        override fun orderAlternatives(variable: VarRef, alternatives: List<SearchDecision>): List<SearchDecision> =
            lpHints?.orderCheckedHistory(lpEngine, variable, alternatives) ?: alternatives
    }

    private val rootPhase = RootPhase()
    override val root: BacktrackRootRelaxation get() = rootPhase

    override fun preparation(): Iterator<Unit> = lpEngine.preparation()

    override fun attachPropagator(session: PropagationSession): SearchComponent? {
        if (lpEngine.lpRelaxer == null) return null
        lpEngine.cpAdapter.attach(session, feasibility = false)
        return lpEngine.propagator
    }

    override fun chargedDecisionReceipt(cancellation: ExecutionControl): ((SearchDecision) -> Unit)? =
        lpHints?.chargedDecisionReceipt(cancellation)

    override fun stripEnergyFloor(
        session: PropagationSession,
        cancellation: ExecutionControl,
        charge: (Long) -> Unit,
    ): StripEnergyFloor? = lpEngine.stripEnergyFloor(session, cancellation, charge)

    override fun pruneNode(request: BacktrackNodePruneRequest): BacktrackPruneResult {
        lpEngine.fixingCutoff = if (request.gapCutoff) request.effectiveBound else Double.NaN
        lpEngine.onNodePrimalProposal = request.onPrimalProposal
        lpHints?.beginNode(request.decisionLevel, request.lpBound)
        val pruned = try {
            lpEngine.pruneNode(request.session, request.lpBound, request.singleObjVarId, request.singleObjAscending)
        } finally {
            lpEngine.onNodePrimalProposal = null
        }
        lpEngine.fixingCutoff = Double.NaN
        lpHints?.finishNode()
        if (!pruned) return BacktrackPruneResult.Expanded
        return BacktrackPruneResult.Pruned(
            backjump = lpEngine.lastBackjump(),
            bound = lpEngine.lastPruneBound,
            onBackjump = { sink.lp.observeBackjump() },
        )
    }

    override fun drainNogoods(): List<RelaxationNogood> {
        val entries = lpEngine.lpNogoods?.drain() ?: return emptyList()
        if (entries.isEmpty()) return emptyList()
        return entries.map { RelaxationNogood(it.literals, it.registered) }
    }

    override fun discardNogoods() {
        lpEngine.lpNogoods?.drain()
    }

    override fun exchangeCuts() {
        params.cutExchange?.let { lpEngine.exchangeCuts(it) }
    }

    override fun beginRebind() {
        lpHints?.resetScope()
        lpEngine.resetComponentFragmentEvidence()
    }

    override fun finishRebind() {
        rootPhase.closeStep()
        rootBoundHandoffBaseline = null
        rootBoundHandoffFloorCaptured = false
        lpEngine.discardRootLayoutPreparation()
        lpEngine.resetRootBoundSearch()
        lpEngine.rootRoundingWarmStart = null
        lpEngine.rootRoundingInterrupted = false
    }

    override fun releasePersistentSolvers() = lpEngine.releasePersistentSolvers()

    override fun totalSolveWork(): Long = lpEngine.totalSolveWork()

    override fun close() {
        lpHints?.resetScope()
        rootPhase.closeStep()
        lpEngine.close()
    }

    // The run's cancellation, the root's own work limit and the shared LP work allowance. A clock here would keep a
    // different set of cuts on every run; a work limit makes the harvest a property of the model.
    private fun rootLpBudget(): ExecutionControl = params.cancellation or ExecutionControl {
        lpEngine.rootWorkSpent() || lpEngine.lpWorkAllowanceSpent(sink.lp.standaloneWork)
    }

    private inner class RootPhase : BacktrackRootRelaxation {
        override val effectiveWorkLimit: Long get() = lpEngine.effectiveRootWorkLimit()
        override val roundingQueryPaused: Boolean
            get() = lpEngine.rootRoundingQueryPaused || step?.pending == true || pump?.pending == true

        override fun prepareLayout(stop: ExecutionControl, pause: ExecutionControl): Boolean =
            if (lpEngine.isLpTree) true else lpEngine.prepareRootLayout(stop, pause)

        override fun discardLayout() = lpEngine.discardRootLayoutPreparation()

        override fun runPreparation(host: BacktrackRootHost) {
            val rootToken = rootLpBudget()
            if (!lpEngine.isLpTree) {
                val admissionStarted = if (lpEngine.lpRelaxer != null) TimeSource.Monotonic.markNow() else null
                var admissionOutcome = "DUTY_SKIPPED"
                if (rootLpDutyCycle.allows(lpEngine.totalSolveWork())) {
                    val before = lpEngine.totalSolveWork()
                    admissionOutcome = if (initRootLp(host, rootToken)) "QUERIED" else "RELAXER_DECLINED"
                    rootLpDutyCycle.record(before, lpEngine.totalSolveWork())
                }
                admissionStarted?.let {
                    sink.lp.observePrimalPhase("ROOT_ADMISSION", admissionOutcome, it.elapsedNow().inWholeNanoseconds)
                }
            }
            // Objective shaving: each raise is proved by the LP and propagation.
            if (lpEngine.params.lpPlan.objectiveShaving) {
                host.singleObjective?.let { obj ->
                    lpEngine.shaveObjectiveLb(obj.varId, obj.ascending, rootToken)?.let { lb ->
                        host.session.implyIntAtLeast(obj.varId, lb)
                    }
                }
            }
            // Variable shaving: each tightening is proved by the LP and propagation.
            if (lpEngine.params.lpPlan.variableShaving) {
                for (sb in lpEngine.shaveVariableBounds(rootToken)) {
                    host.session.implyIntAtLeast(sb.varId, sb.lo)
                    host.session.implyIntAtMost(sb.varId, sb.hi)
                }
            }
        }

        private var step: LpRootStep? = null
        private var stepOpened = false
        private var pump: RootFeasibilityPump? = null

        fun closeStep() {
            step?.close()
            step = null
            pump?.close()
            pump = null
        }

        // The step stays open while the roundings run: its LP completes their continuous columns.
        override fun runPrimal(host: BacktrackRootHost): BacktrackRootPrimalResult =
            rootPrimal(host).also { if (!it.roundingPending) closeStep() }

        private fun rootPrimal(host: BacktrackRootHost): BacktrackRootPrimalResult {
            val rootToken = rootLpBudget()
            if (!lpEngine.params.lpPlan.probe || lpEngine.lpRelaxer == null) {
                lpEngine.rootRoundingWarmStart = null
                return BacktrackRootPrimalResult(incumbent = null, roundingPending = false)
            }
            var installed: MinimizeResult.WithSample? = null

            // A rounding is a leaf of this arm's propagation; the first one to improve the incumbent stops the
            // heuristic.
            fun accept(proposal: Sample): Sample? {
                val started = TimeSource.Monotonic.markNow()
                var outcome = "IMPROVING"
                try {
                    val completed = step?.completeReals(proposal, rootToken) ?: if (step == null) proposal else {
                        outcome = "ROOT_LP_INFEASIBLE"
                        return null
                    }
                    val accepted = host.acceptPrimalProposal(completed, rootToken) { outcome = it }
                    if (accepted != null) installed = accepted
                    return accepted?.sample
                } finally {
                    sink.lp.observePrimalPhase("PRIMAL_PROPOSAL", outcome, started.elapsedNow().inWholeNanoseconds)
                }
            }
            val initial = host.pooledInitial()
            if (pump == null) {
                val stepPending = advanceStep(host, rootToken, initial, ::accept)
                if (stepPending) return BacktrackRootPrimalResult(roundingPending = true)
                if (step?.refuted == true) return BacktrackRootPrimalResult(refuted = true)
                if (installed != null) return BacktrackRootPrimalResult(installed)
                if (handoffRootBound(host)) return BacktrackRootPrimalResult(incumbent = null, roundingPending = false)
                val rounded = lpEngine.lpRoundingProbe(objective, rootToken, initial = initial, accept = ::accept)
                lpEngine.continuedRootLowerBound?.let { publishRootLpBound(host, it) }
                if (handoffRootBound(host, afterQuery = true)) {
                    return BacktrackRootPrimalResult(incumbent = installed, roundingPending = false)
                }
                if (rounded == null && canResumeRootWork(host, lpEngine.rootRoundingInterrupted)) {
                    return BacktrackRootPrimalResult(incumbent = null, roundingPending = true)
                }
                lpEngine.rootRoundingWarmStart = null
                if (rounded != null || lpEngine.rootRoundingAbandoned) {
                    return BacktrackRootPrimalResult(incumbent = installed, roundingPending = false)
                }
                pump = RootFeasibilityPump(lpEngine, objective, initial, tuning, step)
            }
            val currentPump = checkNotNull(pump).also { it.advance(rootToken, ::accept) }
            val pending = installed == null && currentPump.pending && canResumeRootWork(host, interrupted = true)
            return BacktrackRootPrimalResult(incumbent = installed, roundingPending = pending)
        }

        private fun handoffRootBound(host: BacktrackRootHost, afterQuery: Boolean = false): Boolean {
            if (!pausable || host.decisionLimit <= 0L || problem.numRealVars != 0 ||
                !lpEngine.ordinaryRootHandoffActive ||
                !lpEngine.rootRoundingQueryPaused || lpEngine.measuredRootLowerBound == null
            ) return false
            val defer = lpEngine.deferRootHandoff(afterQuery)
            if (!rootBoundHandoffFloorCaptured) return false
            val baseline = rootBoundHandoffBaseline ?: return false
            val lower = lpEngine.measuredRootLowerBound ?: return false
            if (!baseline.isFinite() || ceil(lower) <= ceil(baseline)) return false
            if (defer) {
                sink.lp.observePrimalPhase("PRIMAL_CONTINUATION", "PROGRESS_DEFERRED", 0L)
                return false
            }
            // A checked global bound survives retirement of its unfinished numerical cursor.
            lpEngine.handoffRootBoundSearch()
            sink.lp.observePrimalPhase("PRIMAL_CONTINUATION", "BOUND_SEARCH_HANDOFF", 0L)
            return true
        }

        // True when a later slice is to go on with the step. A slice that ends while the step opens leaves it closed.
        private fun advanceStep(
            host: BacktrackRootHost,
            token: ExecutionControl,
            initial: Sample?,
            accept: (Sample) -> Sample?,
        ): Boolean {
            if (!stepOpened) {
                step = LpRootStep.open(lpEngine, ExecutionControl {
                    host.solveCancelled() || lpEngine.rootWorkSpent() ||
                        lpEngine.lpWorkAllowanceSpent(sink.lp.standaloneWork)
                })
                stepOpened = step != null || !token()
            }
            val current = step ?: return !stepOpened && canResumeRootWork(host, interrupted = true)
            if (!current.pending) return false
            val deferDive = pausable && host.decisionLimit > 0L && lpEngine.rootSliceWorkAllowance() != null
            current.advance(token, initial, { publishRootLpBound(host, it) }, deferDive, accept)
            if (current.pending && canResumeRootWork(host, interrupted = true)) return true
            current.abandon()
            return false
        }

        private fun canResumeRootWork(host: BacktrackRootHost, interrupted: Boolean): Boolean {
            val outcome = when {
                !pausable -> "NOT_PAUSABLE"
                !interrupted -> "NOT_INTERRUPTED"
                host.solveCancelled() -> "RUN_CANCELLED"
                lpEngine.rootWorkSpent() -> "ROOT_WORK_SPENT"
                lpEngine.lpWorkAllowanceSpent(sink.lp.standaloneWork) -> "LP_WORK_SPENT"
                else -> "PENDING"
            }
            sink.lp.observePrimalPhase("PRIMAL_CONTINUATION", outcome, 0L)
            return outcome == "PENDING"
        }

        // Harvest the global cut pool and capture the root relaxation bound; search bounds only from level 1 down, so
        // this is the sole root capture.
        private fun initRootLp(host: BacktrackRootHost, token: ExecutionControl): Boolean {
            if (lpEngine.rootBoundHandoffTracked && rootBoundHandoffBaseline == null) {
                val domain = host.linearDomainLowerBound()
                val shared = params.objectiveLowerBoundSupplier?.invoke()?.takeIf { it.isFinite() }
                val baseline = listOfNotNull(domain, shared).maxOrNull() ?: Double.NaN
                rootBoundHandoffBaseline = baseline
                lpEngine.rootRoundingBaseline = baseline
            }
            val relaxer = lpEngine.harvestRootRelaxation(token) ?: return false
            val rootBound = lpEngine.rootLpRelaxationBound(relaxer, lpEngine.lpGlobalCuts, token)
            captureRootHandoffFloor(rootBound)
            sink.lp.observeRootBound(0, rootBound)
            // A sound global lower bound a peer can pair with its own incumbent; NaN means no LP structure.
            if (!rootBound.isNaN()) params.objectiveLowerBoundSink?.invoke(rootBound)
            host.noteProvedRootBound(rootBound)
            return true
        }

        private fun captureRootHandoffFloor(rootBound: Double) {
            if (!lpEngine.rootBoundHandoffTracked || rootBoundHandoffFloorCaptured || !rootBound.isFinite()) return
            val captured = maxOf(rootBound, rootBoundHandoffBaseline?.takeIf { it.isFinite() } ?: rootBound)
            rootBoundHandoffBaseline = captured
            lpEngine.rootRoundingBaseline = captured
            rootBoundHandoffFloorCaptured = true
        }

        private fun publishRootLpBound(host: BacktrackRootHost, rootBound: Double) {
            captureRootHandoffFloor(rootBound)
            if (!rootBound.isFinite() || rootBound <= host.provedRootBound) return
            sink.lp.observeRootBound(0, rootBound)
            params.objectiveLowerBoundSink?.invoke(rootBound)
            host.noteProvedRootBound(rootBound)
            observeClaimConsumed(sink.lp.solveObserver(LpRoute.ROOT), "BOUND")
        }
    }
}
