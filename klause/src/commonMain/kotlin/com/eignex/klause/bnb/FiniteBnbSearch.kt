package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.GapBoundedSearch
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

/**
 * [ResumableSearch] implementation backed by [BnbEngine] and [FiniteBnbAdapter] for finite LP
 * optimization workers (`bt/lp-default`, `bt/lp-aggressive`, `bt/lp-lbtree`).
 */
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
    ),
) : ResumableSearch, GapBoundedSearch {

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
    private var cachedRootCutRounds: Long = 0L
    private var cachedRootCutsAdded: Long = 0L
    private var pendingCallback: ((MinimizeResult.WithSample) -> Unit)? = null

    override val isDone: Boolean get() = result != null

    override val appliedOptimalityGap: Boolean
        get() = (fallback as? GapBoundedSearch)?.appliedOptimalityGap
            ?: ((engine?.terminal as? BnbTerminal.Optimal)?.gapClosed == true)

    override val gapFloor: Double
        get() = (fallback as? GapBoundedSearch)?.gapFloor
            ?: if (appliedOptimalityGap) (engine?.globalDualBound ?: Double.POSITIVE_INFINITY)
            else Double.POSITIVE_INFINITY

    override val exhaustionBound: Double
        get() = (fallback as? GapBoundedSearch)?.exhaustionBound ?: recordedExhaustionBound

    override val work: Long
        get() = fallback?.work ?: (engine?.stats?.nodesProcessed ?: 0L)

    override val stats: SolveStats
        get() = fallback?.stats ?: buildStats()

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        result?.let { return it }
        check(!closed) { "cannot advance a closed branch-and-bound search" }
        val stop = params.cancellation.includingStop(global)

        pendingCallback = onIncumbent
        try {
            if (!initialized) {
                initialized = true
                sink.start()
                if (stop()) {
                    return finish(MinimizeResult.Unknown(stopReason(stop), buildStats()))
                }
                // Check root infeasibility directly before building LP.
                val rootSession = PropagationSession(problem, stop)
                if (rootSession.isUnsatAtRoot) {
                    rootSession.releaseRetainedState()
                    return finish(MinimizeResult.Infeasible(stats = buildStats()))
                }
                rootSession.releaseRetainedState()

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
                val done = cp.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
                if (done != null) result = done
                return done
            }

            val eng = checkNotNull(engine)
            val nodesBefore = eng.stats.nodesProcessed
            // Always allow the root node (node 1, 0 search branches) even if a peer exhausted nodeBudget.
            val budgetedStop = if (params.nodeBudget != null) {
                val budget = params.nodeBudget
                ExecutionControl { stop() || (eng.stats.nodesProcessed > 1L && budget.exhausted()) }
            } else stop
            val effectiveSliceNodes = params.nodeBudget?.let { nb ->
                val rem = (nb.limit - nb.spent).coerceAtLeast(if (nodesBefore == 0L) 1L else 0L)
                if (sliceNodes < 0L) rem else minOf(sliceNodes, rem)
            } ?: sliceNodes

            val terminal = eng.runSlice(budgetedStop, sliceMillis, effectiveSliceNodes)
            val deltaNodes = eng.stats.nodesProcessed - nodesBefore
            if (deltaNodes > 0L) {
                params.nodeBudget?.let { nb ->
                    repeat(deltaNodes.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()) { nb.spend() }
                }
            }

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
                recordedExhaustionBound = minOf(gapFloor, terminal.dualBound, terminal.objective)
                if (terminal.gapClosed) {
                    MinimizeResult.Optimal(sample, terminal.objective, snapshot, gapBound = terminal.dualBound)
                } else {
                    MinimizeResult.Optimal(sample, terminal.objective, snapshot)
                }
            }
            BnbTerminal.Infeasible -> {
                val external = minOf(
                    readExternalBound(),
                    params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY,
                )
                recordedExhaustionBound = minOf(gapFloor, external, bestObjective)
                if (external.isFinite()) {
                    // Exhausted under an external cutoff from a peer.
                    val sample = bestSample
                    if (sample != null) {
                        MinimizeResult.BestFound(sample, bestObjective, TerminationReason.SearchExhausted, snapshot)
                    } else {
                        MinimizeResult.Unknown(TerminationReason.SearchExhausted, snapshot)
                    }
                } else {
                    MinimizeResult.Infeasible(stats = snapshot)
                }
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
        adapter?.let {
            cachedRootCutRounds = it.rootCutRoundsRun.toLong()
            cachedRootCutsAdded = it.rootCutsAddedCount.toLong()
            it.close()
        }
        adapter = null
    }
}
