package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.engine.GapBoundedSearch
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

// `ResumableSearch` (and `FiniteBnbSolve` for satisfaction) backed by `BnbEngine` and
// `FiniteBnbAdapter` for finite LP workers (`bt/lp-default`, `bt/lp-aggressive`).
internal class FiniteBnbSearch(
    private val problem: BakedProblem,
    private val objective: LinearObjective?,
    private val params: BacktrackParams,
    private val lpConfig: LpConfig,
    private val solveContext: LpSolveContext,
    private val readExternalBound: () -> Double = { Double.POSITIVE_INFINITY },
    private val bnbConfig: BnbConfig = BnbConfig(
        branchingMode = if (params.lpPlan.branching) {
            BnbBranchingMode.RELIABILITY_PSEUDOCOST
        } else {
            BnbBranchingMode.FIRST_FRACTIONAL
        },
        rootCutRounds = lpConfig.resolved(LpTechnique.CUTS),
        integralityTolerance = lpIntegralityTolerance(solveContext.feasibilityTolerance),
        boundPruningTolerance = if (solveContext.numericalDeductions) {
            bnbBoundPruningTolerance(solveContext.feasibilityTolerance)
        } else {
            0.0
        },
        dfsTieBreak = objective == null,
    ),
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val sharedBnbTrees: SharedBnbTrees? = null,
) : SlicePausableSearch, GapBoundedSearch {

    private val sink = SolveStatsSink(backend = "bnb", lpProbeRoute = LpRoute.NODE)
    private var adapter: FiniteBnbAdapter? = null
    private var engine: BnbEngine? = null
    private var fallback: ResumableSearch? = null
    private var fallbackSolve: ResumableSolve? = null
    private var initialized = false
    private var hasRunSlice = false
    private var closed = false
    private var result: MinimizeResult? = null
    private var solveResult: SolveResult? = null
    private var bestSample: Sample? = null
    private var bestObjective: Double = Double.POSITIVE_INFINITY
    private var recordedExhaustionBound: Double = Double.NEGATIVE_INFINITY
    private var terminalAppliedGap: Boolean = false
    private var terminalGapFloor: Double = Double.POSITIVE_INFINITY
    private var cachedRootCutRounds: Long = 0L
    private var cachedRootCutsAdded: Long = 0L
    private var retainedNodes: Long = 0L
    private var retainedBnbStats: BnbStats? = null
    private var retainedLpWork: Long = 0L
    private var retainedPropagationWork: Long = 0L
    private var pendingCallback: ((MinimizeResult.WithSample) -> Unit)? = null
    private val slice = SliceBudget(
        nodeCount = { engine?.stats?.nodesProcessed ?: retainedNodes },
        lpWork = { adapter?.totalLpWork ?: retainedLpWork },
        propagationWork = { adapter?.propagationWork ?: retainedPropagationWork },
        ownsWorkDebt = false,
        lpWorkPerNode = bnbConfig.tuning.bnbLpWorkPerNode,
    )

    override val isDone: Boolean get() = result != null || solveResult != null

    override val appliedOptimalityGap: Boolean
        get() = (fallback as? GapBoundedSearch)?.appliedOptimalityGap ?: terminalAppliedGap

    override val gapFloor: Double
        get() = (fallback as? GapBoundedSearch)?.gapFloor ?: terminalGapFloor

    override val exhaustionBound: Double
        get() = (fallback as? GapBoundedSearch)?.exhaustionBound ?: recordedExhaustionBound

    override val work: Long
        get() = fallback?.work ?: fallbackSolve?.work ?: slice.spent()

    override val stats: SolveStats
        get() = fallback?.stats ?: fallbackSolve?.stats ?: buildStats()

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        require(objective != null) { "use FiniteBnbSolve for satisfaction searches without an objective" }
        result?.let { return it }
        check(!closed) { "cannot advance a closed branch-and-bound search" }
        if (pause.isCancelled()) return null
        val stop = params.cancellation.includingStop(global)

        pendingCallback = onIncumbent
        try {
            if (!initialized) {
                openIfNeeded(stop)?.let { outcome ->
                    return when (outcome) {
                        is OpenTerminal.Stopped -> finish(MinimizeResult.Unknown(outcome.reason, buildStats()))
                        OpenTerminal.Infeasible -> finish(MinimizeResult.Infeasible(stats = buildStats()))
                        is OpenTerminal.ExhaustedByCutoff -> {
                            recordedExhaustionBound = outcome.cutoff
                            finish(MinimizeResult.Unknown(TerminationReason.SearchExhausted, buildStats()))
                        }
                    }
                }
            }

            fallback?.let { cp ->
                val done = if (cp is SlicePausableSearch) {
                    cp.runSliceWithPause(global, sliceMillis, sliceNodes, pause, onIncumbent)
                } else {
                    cp.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
                }
                if (done != null) result = done
                return done
            }

            return when (val step = advanceEngineSlice(stop, sliceMillis, sliceNodes, pause)) {
                EngineStep.Paused -> null
                EngineStep.BudgetExhausted -> finish(stopResult(TerminationReason.BudgetExhausted))
                is EngineStep.Finished -> finish(convertTerminal(step.terminal, stop))
            }
        } finally {
            pendingCallback = null
        }
    }

    internal fun runSolveSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
    ): SolveResult? {
        require(objective == null) { "FiniteBnbSolve requires a null objective" }
        solveResult?.let { return it }
        check(!closed) { "cannot advance a closed branch-and-bound search" }
        val stop = params.cancellation.includingStop(global)

        if (!initialized) {
            openIfNeeded(stop)?.let { outcome ->
                return when (outcome) {
                    is OpenTerminal.Stopped -> finishSolve(SolveResult.Unknown(outcome.reason, buildStats()))
                    OpenTerminal.Infeasible -> finishSolve(SolveResult.Unsat(stats = buildStats()))
                    is OpenTerminal.ExhaustedByCutoff ->
                        finishSolve(SolveResult.Unknown(TerminationReason.SearchExhausted, buildStats()))
                }
            }
        }

        fallbackSolve?.let { cp ->
            val done = cp.runSlice(global, sliceMillis, sliceNodes)
            if (done != null) solveResult = done
            return done
        }

        return when (val step = advanceEngineSlice(stop, sliceMillis, sliceNodes, Cancellation.Never)) {
            EngineStep.Paused -> null
            EngineStep.BudgetExhausted -> finishSolve(stopSolveResult(TerminationReason.BudgetExhausted))
            is EngineStep.Finished -> finishSolve(convertSolveTerminal(step.terminal, stop))
        }
    }

    private sealed interface OpenTerminal {
        data class Stopped(val reason: TerminationReason) : OpenTerminal
        data object Infeasible : OpenTerminal
        data class ExhaustedByCutoff(val cutoff: Double) : OpenTerminal
    }

    private sealed interface EngineStep {
        data object Paused : EngineStep
        data object BudgetExhausted : EngineStep
        data class Finished(val terminal: BnbTerminal) : EngineStep
    }

    private fun openIfNeeded(stop: ExecutionControl): OpenTerminal? {
        initialized = true
        sink.start()
        if (stop()) return OpenTerminal.Stopped(stopReason(stop))
        return when (val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = solveContext,
            sink = sink,
            boundSupplier = ::externalBound,
            onLocalIncumbent = { sample, value ->
                if (value < bestObjective) {
                    bestSample = sample
                    bestObjective = value
                    if (objective != null) {
                        params.improvedSolutionSink?.invoke(sample, value)
                        pendingCallback?.invoke(
                            MinimizeResult.BestFound(
                                sample,
                                value,
                                TerminationReason.BudgetExhausted,
                                buildStats(),
                            ),
                        )
                    }
                }
            },
            onDualBound = { bound ->
                if (objective != null) params.objectiveLowerBoundSink?.invoke(bound)
            },
            stop = stop,
            tuning = bnbConfig.tuning,
            lpTuning = bnbConfig.lpTuning,
        )) {
            is FiniteBnbAdapter.OpenOutcome.Ready -> {
                val readyAdapter = opened.adapter
                adapter = readyAdapter
                val registry = sharedBnbTrees
                val hasAssumptions = !params.assumptions.isEmpty || !params.assumptions.deductions.isEmpty
                engine = if (registry != null && !hasAssumptions) {
                    val shared = registry.getOrCreate(readyAdapter.layoutKey(), bnbConfig)
                    readyAdapter.attachSharedTree(shared)
                    BnbEngine(readyAdapter, bnbConfig, shared.pseudocosts, shared = shared)
                } else {
                    BnbEngine(readyAdapter, bnbConfig)
                }
                null
            }
            FiniteBnbAdapter.OpenOutcome.Infeasible ->
                if (stop()) OpenTerminal.Stopped(stopReason(stop)) else OpenTerminal.Infeasible
            is FiniteBnbAdapter.OpenOutcome.ExhaustedByExternalCutoff ->
                if (stop()) OpenTerminal.Stopped(stopReason(stop)) else OpenTerminal.ExhaustedByCutoff(opened.cutoff)
            FiniteBnbAdapter.OpenOutcome.Unsupported -> {
                // Model had no LP-emittable relaxation; delegate cleanly to standard CP backtrack.
                val cpSolver = com.eignex.klause.backtrack.BacktrackSolver(
                    problem, solveContext, tuning = backtrackTuning, lpTuning = bnbConfig.lpTuning,
                )
                val obj = objective
                if (obj != null) {
                    fallback = cpSolver.resumable(obj, params.copy(objectiveBoundSupplier = ::externalBound))
                } else {
                    fallbackSolve = cpSolver.resumableSolve(params)
                }
                null
            }
        }
    }

    private fun advanceEngineSlice(
        stop: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
    ): EngineStep {
        if (pause.isCancelled() || sliceNodes == 0L) return EngineStep.Paused
        val eng = checkNotNull(engine)
        val nodesBefore = eng.stats.nodesProcessed
        if (nodesBefore > 0L && params.nodeBudget?.exhausted() == true) {
            return EngineStep.BudgetExhausted
        }
        if (hasRunSlice) {
            adapter?.onSliceResume(stop)
        }
        hasRunSlice = true
        var chargedNodes = nodesBefore
        fun flushNodes() {
            val delta = eng.stats.nodesProcessed - chargedNodes
            if (delta > 0L) {
                chargedNodes = eng.stats.nodesProcessed
                params.nodeBudget?.allowance?.spendWork(delta)
            }
        }
        // Always allow the root node (node 1, 0 search branches) even if a peer exhausted nodeBudget.
        val budgetedStop = if (params.nodeBudget != null) {
            val budget = params.nodeBudget
            stop.includingStop(ExecutionControl { eng.stats.nodesProcessed > 1L && budget.exhausted() })
        } else stop
        val effectiveSliceNodes = params.nodeBudget?.let { nb ->
            val rem = nb.decisionsLeft().coerceAtLeast(if (nodesBefore == 0L) 1L else 0L)
            if (sliceNodes < 0L) rem else minOf(sliceNodes, rem)
        } ?: sliceNodes

        slice.begin(sliceMillis, sliceNodes)
        val lpStart = adapter?.totalLpWork ?: 0L
        val lpPerNode = bnbConfig.tuning.bnbLpWorkPerNode
        val lpAllowance = if (sliceNodes > 0L) {
            sliceNodes.coerceAtMost(Long.MAX_VALUE / lpPerNode) * lpPerNode
        } else 0L
        val terminal = eng.runSlice(
            budgetedStop,
            sliceMillis,
            effectiveSliceNodes,
            lpPause = {
                pause.isCancelled() ||
                    (lpAllowance > 0L && ((adapter?.totalLpWork ?: 0L) - lpStart) >= lpAllowance)
            },
        ) {
            flushNodes()
            slice.charge()
            slice.workExpired() || pause.isCancelled()
        }
        slice.charge()
        flushNodes()

        if (terminal == null) {
            if (params.nodeBudget?.exhausted() == true) {
                return EngineStep.BudgetExhausted
            }
            adapter?.onSlicePause()
            return EngineStep.Paused
        }
        return EngineStep.Finished(terminal)
    }

    private fun externalBound(): Double = if (objective == null) {
        Double.POSITIVE_INFINITY
    } else {
        minOf(readExternalBound(), params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY)
    }

    private fun convertSolveTerminal(terminal: BnbTerminal, stop: ExecutionControl): SolveResult {
        val snapshot = buildStats()
        return when (terminal) {
            is BnbTerminal.Optimal -> SolveResult.Sat(terminal.witness as Sample, snapshot)
            BnbTerminal.Infeasible -> SolveResult.Unsat(stats = snapshot)
            is BnbTerminal.ExhaustedByCutoff -> {
                val sample = bestSample ?: terminal.incumbentWitness as? Sample
                if (sample != null) SolveResult.Sat(sample, snapshot)
                else SolveResult.Unknown(TerminationReason.SearchExhausted, snapshot)
            }
            is BnbTerminal.Unbounded -> SolveResult.Unknown(TerminationReason.Unsupported, snapshot)
            is BnbTerminal.Stopped -> {
                val reason = if (terminal.reason == TerminationReason.Cancelled) stopReason(stop) else terminal.reason
                val sample = bestSample ?: terminal.incumbentWitness as? Sample
                if (sample != null) SolveResult.Sat(sample, snapshot)
                else SolveResult.Unknown(reason, snapshot)
            }
        }
    }

    private fun stopSolveResult(reason: TerminationReason): SolveResult {
        val snapshot = buildStats()
        return bestSample?.let { SolveResult.Sat(it, snapshot) } ?: SolveResult.Unknown(reason, snapshot)
    }

    private fun finishSolve(verdict: SolveResult): SolveResult {
        adapter?.onSearchEnd()
        sink.stop()
        val qualified = verdict.withSourceSemantics(problem.semantics)
        solveResult = qualified
        return qualified
    }

    private fun convertTerminal(terminal: BnbTerminal, stop: ExecutionControl): MinimizeResult {
        val snapshot = buildStats()
        return when (terminal) {
            is BnbTerminal.Optimal -> {
                val sample = terminal.witness as Sample
                terminalAppliedGap = terminal.gapClosed
                terminalGapFloor = if (terminal.gapClosed) terminal.dualBound else Double.POSITIVE_INFINITY
                recordedExhaustionBound = minOf(terminalGapFloor, terminal.dualBound, terminal.objective)
                MinimizeResult.Optimal(sample, terminal.objective, snapshot,
                    gapBound = if (terminal.gapClosed) terminal.dualBound else null)
            }
            is BnbTerminal.ExhaustedByCutoff -> {
                terminalAppliedGap = terminal.gapClosed
                terminalGapFloor = if (terminal.gapClosed) terminal.dualBound else Double.POSITIVE_INFINITY
                val sharedSample = terminal.incumbentWitness as? Sample
                val sharedObj = terminal.incumbentObjective
                val (sample, obj) = when {
                    bestSample != null && (sharedObj == null || bestObjective <= sharedObj) ->
                        bestSample to bestObjective
                    sharedSample != null && sharedObj != null && sharedObj.isFinite() ->
                        sharedSample to sharedObj
                    else -> bestSample to bestObjective
                }
                recordedExhaustionBound = minOf(terminalGapFloor, terminal.dualBound, terminal.cutoff, obj)
                if (sample != null && obj.isFinite()) {
                    MinimizeResult.BestFound(sample, obj, TerminationReason.SearchExhausted, snapshot)
                } else {
                    MinimizeResult.Unknown(TerminationReason.SearchExhausted, snapshot)
                }
            }
            BnbTerminal.Infeasible -> {
                recordedExhaustionBound = Double.POSITIVE_INFINITY
                MinimizeResult.Infeasible(stats = snapshot)
            }
            is BnbTerminal.Unbounded -> {
                val witness = terminal.witness as? FiniteBnbUnboundedWitness
                if (witness != null) {
                    MinimizeResult.Unbounded(witness.sample, witness.objective, witness.direction, snapshot)
                } else {
                    MinimizeResult.Unknown(TerminationReason.Unsupported, snapshot)
                }
            }
            is BnbTerminal.Stopped -> {
                val reason = if (terminal.reason == TerminationReason.Cancelled) stopReason(stop) else terminal.reason
                val sharedSample = terminal.incumbentWitness as? Sample
                val sharedObj = terminal.incumbentObjective
                val (sample, obj) = when {
                    bestSample != null && (sharedObj == null || bestObjective <= sharedObj) ->
                        bestSample to bestObjective
                    sharedSample != null && sharedObj != null && sharedObj.isFinite() ->
                        sharedSample to sharedObj
                    else -> bestSample to bestObjective
                }
                if (sample != null && obj.isFinite()) {
                    MinimizeResult.BestFound(sample, obj, reason, snapshot)
                } else {
                    MinimizeResult.Unknown(reason, snapshot)
                }
            }
        }
    }

    private fun stopResult(reason: TerminationReason): MinimizeResult {
        val snapshot = buildStats()
        val sample = bestSample
        return if (sample != null && bestObjective.isFinite()) {
            MinimizeResult.BestFound(sample, bestObjective, reason, snapshot)
        } else {
            MinimizeResult.Unknown(reason, snapshot)
        }
    }

    private fun stopReason(stop: ExecutionControl): TerminationReason = when {
        stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        params.nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }

    private fun finish(verdict: MinimizeResult): MinimizeResult {
        adapter?.onSearchEnd()
        sink.stop()
        val qualified = verdict.withSourceSemantics(problem.semantics)
        result = qualified
        return qualified
    }

    private fun buildStats(): SolveStats {
        val s = engine?.stats ?: retainedBnbStats
        val ad = adapter
        val base = sink.snapshot()
        if (s == null) return base
        if (ad != null) {
            cachedRootCutRounds = ad.rootCutRoundsRun.toLong()
            cachedRootCutsAdded = ad.rootCutsAddedCount.toLong()
        }
        val bnbTelemetry = s.telemetry(cachedRootCutRounds, cachedRootCutsAdded) + ("bnbRestarts" to s.restarts)
        return base.copy(
            search = base.search.copy(
                nodes = com.eignex.kumulant.stat.summary.SumResult(s.nodesProcessed.toDouble()),
                fails = com.eignex.kumulant.stat.summary.SumResult(
                    (s.prunedByBound + s.prunedByInfeasibility + s.prunedByPropagation).toDouble(),
                ),
                restarts = com.eignex.kumulant.stat.summary.SumResult(s.restarts.toDouble()),
                peakDepth = com.eignex.kumulant.stat.summary.MaxResult(s.maxDepth.toDouble()),
                learning = base.search.learning + bnbTelemetry,
            ),
        )
    }

    override fun close() {
        if (closed) return
        closed = true
        sink.stop()
        fallback?.close()
        fallback = null
        fallbackSolve?.close()
        fallbackSolve = null
        engine?.let {
            retainedNodes = it.stats.nodesProcessed
            retainedBnbStats = it.stats
            it.close()
        }
        engine = null
        adapter?.let {
            cachedRootCutRounds = it.rootCutRoundsRun.toLong()
            cachedRootCutsAdded = it.rootCutsAddedCount.toLong()
            retainedLpWork = it.totalLpWork
            retainedPropagationWork = it.propagationWork
            it.close()
        }
        adapter = null
    }
}

// Satisfaction-only `ResumableSolve` handle backed by a zero-objective `FiniteBnbSearch`.
internal class FiniteBnbSolve(private val search: FiniteBnbSearch) : ResumableSolve {
    override val isDone: Boolean get() = search.isDone
    override val stats: SolveStats get() = search.stats
    override val work: Long get() = search.work

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        search.runSolveSlice(global, sliceMillis, sliceNodes)

    override fun close() = search.close()
}
