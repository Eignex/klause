package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackTuning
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

// `ResumableSearch` (and `BnbSolve` for satisfaction) backed by `BnbEngine` and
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
) : BnbSearchHandle<FiniteBnbAdapter>(
    sink = SolveStatsSink(backend = "bnb", lpProbeRoute = LpRoute.NODE),
    lifetimeStop = params.cancellation,
    nodeBudget = params.nodeBudget,
    lpWorkPerNode = bnbConfig.tuning.bnbLpWorkPerNode,
    opensOnEmptySlice = true,
), GapBoundedSearch {

    private var fallback: ResumableSearch? = null
    private var fallbackSolve: ResumableSolve? = null
    private var recordedExhaustionBound: Double = Double.NEGATIVE_INFINITY
    private var terminalAppliedGap: Boolean = false
    private var terminalGapFloor: Double = Double.POSITIVE_INFINITY
    private var cachedRootCutRounds: Long = 0L
    private var cachedRootCutsAdded: Long = 0L

    override val appliedOptimalityGap: Boolean
        get() = (fallback as? GapBoundedSearch)?.appliedOptimalityGap ?: terminalAppliedGap

    override val gapFloor: Double
        get() = (fallback as? GapBoundedSearch)?.gapFloor ?: terminalGapFloor

    override val exhaustionBound: Double
        get() = (fallback as? GapBoundedSearch)?.exhaustionBound ?: recordedExhaustionBound

    override val work: Long
        get() = fallback?.work ?: fallbackSolve?.work ?: super.work

    override val stats: SolveStats
        get() = fallback?.stats ?: fallbackSolve?.stats ?: buildStats()

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        require(objective != null) { "use BnbSolve for satisfaction searches without an objective" }
        return super.runSliceWithPause(global, sliceMillis, sliceNodes, pause, onIncumbent)
    }

    override fun runSolveSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        require(objective == null) { "BnbSolve requires a null objective" }
        return super.runSolveSlice(global, sliceMillis, sliceNodes)
    }

    override fun delegateSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val cp = checkNotNull(fallback)
        return if (cp is SlicePausableSearch) {
            cp.runSliceWithPause(global, sliceMillis, sliceNodes, pause, onIncumbent)
        } else {
            cp.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
        }
    }

    override fun delegateSolveSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        checkNotNull(fallbackSolve).runSlice(global, sliceMillis, sliceNodes)

    override fun openTree(stop: ExecutionControl): BnbTerminal? {
        if (stop()) return stopped(TerminationReason.Cancelled)
        return when (val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = solveContext,
            sink = sink,
            boundSupplier = ::externalBound,
            onLocalIncumbent = { sample, value ->
                if (keepIfBetter(sample, value) && objective != null) {
                    params.improvedSolutionSink?.invoke(sample, value)
                    publishIncumbent(sample, value)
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
                attach(opened.adapter) { createEngine(opened.adapter) }
                null
            }
            FiniteBnbAdapter.OpenOutcome.Infeasible ->
                if (stop()) stopped(TerminationReason.Cancelled) else BnbTerminal.Infeasible
            is FiniteBnbAdapter.OpenOutcome.ExhaustedByExternalCutoff ->
                if (stop()) {
                    stopped(TerminationReason.Cancelled)
                } else {
                    BnbTerminal.ExhaustedByCutoff(opened.cutoff, dualBound = opened.cutoff, exactDualBound = null)
                }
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

    private fun createEngine(tree: FiniteBnbAdapter): BnbEngine {
        val registry = sharedBnbTrees
        val hasAssumptions = !params.assumptions.isEmpty || !params.assumptions.deductions.isEmpty
        if (registry == null || hasAssumptions) return BnbEngine(tree, bnbConfig)
        val shared = registry.getOrCreate(tree.layoutKey(), bnbConfig)
        tree.attachSharedTree(shared)
        return BnbEngine(tree, bnbConfig, shared.pseudocosts, shared = shared)
    }

    override fun lpWork(adapter: FiniteBnbAdapter): Long = adapter.totalLpWork

    override fun propagationWork(adapter: FiniteBnbAdapter): Long = adapter.propagationWork

    override fun onSliceResume(stop: ExecutionControl) {
        adapter?.onSliceResume(stop)
    }

    override fun onSlicePause() {
        adapter?.onSlicePause()
    }

    override fun lpPause(sliceNodes: Long, pause: Cancellation): () -> Boolean {
        val lpStart = adapter?.totalLpWork ?: 0L
        val lpPerNode = bnbConfig.tuning.bnbLpWorkPerNode
        val lpAllowance = if (sliceNodes > 0L) {
            sliceNodes.coerceAtMost(Long.MAX_VALUE / lpPerNode) * lpPerNode
        } else 0L
        return {
            pause.isCancelled() ||
                (lpAllowance > 0L && ((adapter?.totalLpWork ?: 0L) - lpStart) >= lpAllowance)
        }
    }

    // Names no incumbent, since a shared tree may hold a peer's: the verdict falls back to this worker's own.
    override fun budgetTerminal(engine: BnbEngine): BnbTerminal.Stopped = stopped(TerminationReason.BudgetExhausted)

    override fun stoppedReason(terminal: BnbTerminal.Stopped, stop: ExecutionControl): TerminationReason =
        if (terminal.reason == TerminationReason.Cancelled) stopReason(stop) else terminal.reason

    private fun externalBound(): Double = if (objective == null) {
        Double.POSITIVE_INFINITY
    } else {
        minOf(readExternalBound(), params.objectiveBoundSupplier?.invoke() ?: Double.POSITIVE_INFINITY)
    }

    override fun solveVerdict(terminal: BnbTerminal, stop: ExecutionControl): SolveResult {
        val verdict = super.solveVerdict(terminal, stop)
        endSearch()
        return verdict.withSourceSemantics(problem.semantics)
    }

    override fun minimizeVerdict(terminal: BnbTerminal, stop: ExecutionControl): MinimizeResult {
        val verdict = convertTerminal(terminal, stop)
        endSearch()
        return verdict.withSourceSemantics(problem.semantics)
    }

    private fun endSearch() {
        adapter?.onSearchEnd()
        sink.stop()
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
                // A refutation while opening leaves no tree, and reports no bound.
                if (adapter != null) recordedExhaustionBound = Double.POSITIVE_INFINITY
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
                val reason = stoppedReason(terminal, stop)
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

    private fun buildStats(): SolveStats {
        val base = sink.snapshot()
        val s = treeStats ?: return base
        cacheRootCuts()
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

    private fun cacheRootCuts() {
        adapter?.let {
            cachedRootCutRounds = it.rootCutRoundsRun.toLong()
            cachedRootCutsAdded = it.rootCutsAddedCount.toLong()
        }
    }

    override fun close() {
        cacheRootCuts()
        super.close()
        fallback?.close()
        fallback = null
        fallbackSolve?.close()
        fallbackSolve = null
    }
}
