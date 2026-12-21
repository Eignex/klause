package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.GapBoundedSearch
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

// `ResumableSearch` implementation backed by `BnbEngine` and `FiniteBnbAdapter` for finite LP
// optimization workers (`bt/lp-default`, `bt/lp-aggressive`, `bt/lp-lbtree`).
internal class FiniteBnbSearch(
    private val problem: BakedProblem,
    private val objective: LinearObjective,
    private val params: BacktrackParams,
    private val lpConfig: LpConfig,
    private val solveContext: LpSolveContext,
    private val readExternalBound: () -> Double,
    private val bnbConfig: BnbConfig = BnbConfig(
        branchingMode = if (params.lpPlan.branching) {
            BnbBranchingMode.RELIABILITY_PSEUDOCOST
        } else {
            BnbBranchingMode.FIRST_FRACTIONAL
        },
        rootCutRounds = lpConfig.resolved(LpTechnique.CUTS),
        boundPruningTolerance = if (solveContext.numericalDeductions) 1e-7 else 0.0,
    ),
) : SlicePausableSearch, GapBoundedSearch {

    private val sink = SolveStatsSink(backend = "bnb", lpProbeRoute = LpRoute.NODE)
    private var adapter: FiniteBnbAdapter? = null
    private var engine: BnbEngine? = null
    private var fallback: ResumableSearch? = null
    private var initialized = false
    private var closed = false
    private var result: MinimizeResult? = null
    private var bestSample: Sample? = null
    private var bestObjective: Double = Double.POSITIVE_INFINITY
    private var recordedExhaustionBound: Double = Double.NEGATIVE_INFINITY
    private var terminalAppliedGap: Boolean = false
    private var terminalGapFloor: Double = Double.POSITIVE_INFINITY
    private var cachedRootCutRounds: Long = 0L
    private var cachedRootCutsAdded: Long = 0L
    private var retainedNodes: Long = 0L
    private var retainedLpWork: Long = 0L
    private var retainedPropagationWork: Long = 0L
    private var pendingCallback: ((MinimizeResult.WithSample) -> Unit)? = null
    private val slice = SliceBudget(
        nodeCount = { engine?.stats?.nodesProcessed ?: retainedNodes },
        lpWork = { adapter?.totalLpWork ?: retainedLpWork },
        propagationWork = { adapter?.propagationWork ?: retainedPropagationWork },
        ownsWorkDebt = false,
    )

    override val isDone: Boolean get() = result != null

    override val appliedOptimalityGap: Boolean
        get() = (fallback as? GapBoundedSearch)?.appliedOptimalityGap ?: terminalAppliedGap

    override val gapFloor: Double
        get() = (fallback as? GapBoundedSearch)?.gapFloor ?: terminalGapFloor

    override val exhaustionBound: Double
        get() = (fallback as? GapBoundedSearch)?.exhaustionBound ?: recordedExhaustionBound

    override val work: Long
        get() = fallback?.work ?: slice.spent()

    override val stats: SolveStats
        get() = fallback?.stats ?: buildStats()

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        result?.let { return it }
        check(!closed) { "cannot advance a closed branch-and-bound search" }
        if (pause.isCancelled()) return null
        val stop = params.cancellation.includingStop(global)

        pendingCallback = onIncumbent
        try {
            if (!initialized) {
                initialized = true
                sink.start()
                if (stop()) {
                    return finish(MinimizeResult.Unknown(stopReason(stop), buildStats()))
                }
                when (val opened = FiniteBnbAdapter.open(
                    problem = problem,
                    objective = objective,
                    params = params,
                    lpConfig = lpConfig,
                    solveContext = solveContext,
                    sink = sink,
                    boundSupplier = {
                        val ext = readExternalBound()
                        val supplied = params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY
                        minOf(ext, supplied)
                    },
                    onLocalIncumbent = { sample, value ->
                        if (value < bestObjective) {
                            bestSample = sample
                            bestObjective = value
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
                    },
                    onDualBound = { bound ->
                        params.objectiveLowerBoundSink?.invoke(bound)
                    },
                    stop = stop,
                )) {
                    is FiniteBnbAdapter.OpenOutcome.Ready -> {
                        adapter = opened.adapter
                        engine = BnbEngine(opened.adapter, bnbConfig)
                    }
                    FiniteBnbAdapter.OpenOutcome.Infeasible -> {
                        return finish(
                            if (stop()) MinimizeResult.Unknown(stopReason(stop), buildStats())
                            else MinimizeResult.Infeasible(stats = buildStats()),
                        )
                    }
                    FiniteBnbAdapter.OpenOutcome.Unsupported -> {
                        // Model had no LP-emittable relaxation; delegate cleanly to standard CP backtrack.
                        val boundParams = params.copy(
                            objectiveBoundSupplier = {
                                val ext = readExternalBound()
                                val supplied = params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY
                                minOf(ext, supplied)
                            },
                        )
                        fallback = com.eignex.klause.backtrack.BacktrackSolver(
                            problem, solveContext,
                        ).resumable(objective, boundParams)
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

            if (pause.isCancelled() || sliceNodes == 0L) return null
            val eng = checkNotNull(engine)
            val nodesBefore = eng.stats.nodesProcessed
            if (nodesBefore > 0L && params.nodeBudget?.exhausted() == true) {
                return finish(stopResult(TerminationReason.BudgetExhausted))
            }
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
            val terminal = eng.runSlice(budgetedStop, sliceMillis, effectiveSliceNodes) {
                flushNodes()
                slice.charge()
                slice.workExpired() || pause.isCancelled()
            }
            slice.charge()
            flushNodes()

            if (terminal == null) {
                if (params.nodeBudget?.exhausted() == true) {
                    return finish(stopResult(TerminationReason.BudgetExhausted))
                }
                return null
            }

            return finish(convertTerminal(terminal, stop))
        } finally {
            pendingCallback = null
        }
    }

    private fun convertTerminal(terminal: BnbTerminal, stop: ExecutionControl): MinimizeResult {
        val snapshot = buildStats()
        return when (terminal) {
            is BnbTerminal.Optimal -> {
                val sample = terminal.witness as Sample
                terminalAppliedGap = terminal.gapClosed
                terminalGapFloor = if (terminal.gapClosed) terminal.dualBound else Double.POSITIVE_INFINITY
                recordedExhaustionBound = minOf(terminalGapFloor, terminal.dualBound, terminal.objective)
                if (terminal.gapClosed) {
                    MinimizeResult.Optimal(sample, terminal.objective, snapshot, gapBound = terminal.dualBound)
                } else {
                    MinimizeResult.Optimal(sample, terminal.objective, snapshot)
                }
            }
            is BnbTerminal.ExhaustedByCutoff -> {
                terminalAppliedGap = terminal.gapClosed
                terminalGapFloor = if (terminal.gapClosed) terminal.dualBound else Double.POSITIVE_INFINITY
                recordedExhaustionBound = minOf(terminalGapFloor, terminal.dualBound, terminal.cutoff, bestObjective)
                val sample = bestSample
                if (sample != null) {
                    MinimizeResult.BestFound(sample, bestObjective, TerminationReason.SearchExhausted, snapshot)
                } else {
                    MinimizeResult.Unknown(TerminationReason.SearchExhausted, snapshot)
                }
            }
            BnbTerminal.Infeasible -> {
                recordedExhaustionBound = Double.POSITIVE_INFINITY
                MinimizeResult.Infeasible(stats = snapshot)
            }
            is BnbTerminal.Unbounded -> {
                MinimizeResult.Unknown(TerminationReason.Unsupported, snapshot)
            }
            is BnbTerminal.Stopped -> {
                val reason = if (terminal.reason == TerminationReason.Cancelled) stopReason(stop) else terminal.reason
                stopResult(reason)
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
        sink.stop()
        val qualified = verdict.withSourceSemantics(problem.semantics)
        result = qualified
        return qualified
    }

    private fun buildStats(): SolveStats {
        val eng = engine
        val ad = adapter
        val base = sink.snapshot()
        if (eng == null) return base
        val s = eng.stats
        if (ad != null) {
            cachedRootCutRounds = ad.rootCutRoundsRun.toLong()
            cachedRootCutsAdded = ad.rootCutsAddedCount.toLong()
        }
        val bnbTelemetry = linkedMapOf(
            "bnbNodes" to s.nodesProcessed,
            "bnbNodeLpSolves" to s.nodeLpSolves,
            "bnbRootCutRounds" to cachedRootCutRounds,
            "bnbRootCutsAdded" to cachedRootCutsAdded,
            "bnbTotalLpIterations" to s.totalLpIterations,
            "bnbProbeLpIterations" to s.probeLpIterations,
            "bnbProbeCandidates" to s.probeCandidatesEvaluated,
            "bnbProbeInfeasibleFixings" to s.probeInfeasibleFixings,
            "bnbBranchPseudocost" to s.pseudocostDecisions,
            "bnbBranchProbe" to s.probeDecisions,
            "bnbBranchFallback" to s.fallbackDecisions,
            "bnbBranchAdapter" to s.adapterDecisions,
            "bnbPrunedBound" to s.prunedByBound,
            "bnbPrunedInfeasible" to s.prunedByInfeasibility,
            "bnbPrunedPropagation" to s.prunedByPropagation,
            "bnbPrunedCutoff" to s.prunedByCutoffBeforeSolve,
            "bnbRestarts" to s.restarts,
            "bnbPeakOpenNodes" to s.peakOpenNodes,
        )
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
        engine?.let { retainedNodes = it.stats.nodesProcessed }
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
