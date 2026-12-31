package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.engine.GapBoundedSearch
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.engine.runWithin
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.stopReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MutableExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.WorkStep
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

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
), GapBoundedSearch, SlicePreparation {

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
        get() = saturatedAdd(
            openingWork / bnbConfig.tuning.bnbLpWorkPerNode,
            fallback?.work ?: fallbackSolve?.work ?: super.work,
        )

    override val stats: SolveStats
        get() = fallback?.stats ?: fallbackSolve?.stats ?: buildStats()

    private val openingStop = MutableExecutionControl()
    private var opening: WorkCursor<FiniteBnbAdapter.OpenOutcome>? = null
    private var prepared: FiniteBnbAdapter.OpenOutcome? = null
    private var openingWork = 0L
    private var openingConsumed = false

    override var slicePreparationOnly: Boolean = false
        private set

    override val preparationPending: Boolean
        get() = opening != null || fallback?.preparationPending == true || fallbackSolve?.preparationPending == true

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        require(objective != null) { "use BnbSolve for satisfaction searches without an objective" }
        slicePreparationOnly = false
        val openedBefore = openingConsumed
        val remaining = prepareSlice(allowance) ?: run {
            slicePreparationOnly = true
            return null
        }
        val verdict = super.runSlice(remaining, onIncumbent)
        if (verdict == null) {
            val delegated = fallback as? SlicePreparation
            slicePreparationOnly = when {
                delegated != null -> delegated.slicePreparationOnly
                !openedBefore && (remaining.nodes == 0L || remaining.pause.isCancelled()) -> true
                else -> false
            }
        }
        return verdict
    }

    override fun runSolveSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        require(objective == null) { "BnbSolve requires a null objective" }
        slicePreparationOnly = false
        val openedBefore = openingConsumed
        val remaining = prepareSlice(SliceAllowance(global, sliceMillis, sliceNodes)) ?: run {
            slicePreparationOnly = true
            return null
        }
        val verdict = super.runSolveSlice(global, remaining.millis, remaining.nodes)
        if (verdict == null) {
            val delegated = fallbackSolve as? SlicePreparation
            slicePreparationOnly = when {
                delegated != null -> delegated.slicePreparationOnly
                !openedBefore && remaining.nodes == 0L -> true
                else -> false
            }
        }
        return verdict
    }

    override fun delegateSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = checkNotNull(fallback).runWithin(allowance, onIncumbent)

    override fun delegateSolveSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        checkNotNull(fallbackSolve).runSlice(global, sliceMillis, sliceNodes)

    // Opening and searching share one slice. Only the lifetime token belongs to the retained
    // session, so pausing assembly never turns a partial relaxation into a terminal outcome.
    private fun prepareSlice(allowance: SliceAllowance): SliceAllowance? {
        openingStop.delegate = lifetimeStop.includingStop(allowance.global)
        if (openingConsumed || isDone) return allowance
        if (openingStop() || prepared != null) return allowance
        if (allowance.pause.isCancelled()) return null
        val deadline = if (allowance.millis == Long.MAX_VALUE) null else {
            TimeSource.Monotonic.markNow() + allowance.millis.milliseconds
        }
        val cursor = opening ?: beginOpening().also { opening = it }
        val rate = bnbConfig.tuning.bnbLpWorkPerNode
        val budget = saturatedMul(allowance.nodes.coerceAtLeast(0L), rate)
        val before = openingWork
        val step = cursor.advance(budget) {
            deadline?.hasPassedNow() == true || allowance.pause.isCancelled()
        }
        openingWork = cursor.work
        if (step is WorkStep.Paused) return null
        prepared = (step as WorkStep.Completed<FiniteBnbAdapter.OpenOutcome>).value
        opening = null
        cursor.close()
        val millis = deadline?.let { -it.elapsedNow().inWholeMilliseconds } ?: Long.MAX_VALUE
        val nodes = if (allowance.nodes < 0L) allowance.nodes else {
            (allowance.nodes - (openingWork - before) / rate).coerceAtLeast(0L)
        }
        if (millis <= 0L) return null
        return SliceAllowance(
            allowance.global, millis, nodes, allowance.instructions, allowance.instructionsPerWork, allowance.pause,
        )
    }

    private fun beginOpening(): WorkCursor<FiniteBnbAdapter.OpenOutcome> =
        FiniteBnbAdapter.opening(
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
            stop = openingStop,
            tuning = bnbConfig.tuning,
            lpTuning = bnbConfig.lpTuning,
        )

    override fun openTree(stop: ExecutionControl): BnbTerminal? {
        openingConsumed = true
        val outcome = prepared
        prepared = null
        if (stop()) {
            (outcome as? FiniteBnbAdapter.OpenOutcome.Ready)?.adapter?.close()
            opening?.close()
            opening = null
            return stopped(TerminationReason.Cancelled)
        }
        return when (val opened = checkNotNull(outcome)) {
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
                val cpSolver = com.eignex.klause.backtrack.BacktrackSolver.withLp(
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
        if (terminal.reason == TerminationReason.Cancelled) nodeBudget.stopReason(stop) else terminal.reason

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
                val (sample, obj) = bestKnown(terminal.incumbentWitness, terminal.incumbentObjective)
                recordedExhaustionBound = minOf(terminalGapFloor, terminal.dualBound, terminal.cutoff, obj)
                unproved(sample, obj, TerminationReason.SearchExhausted, snapshot)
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
                val (sample, obj) = bestKnown(terminal.incumbentWitness, terminal.incumbentObjective)
                unproved(sample, obj, reason, snapshot)
            }
        }
    }

    // The better of this worker's own incumbent and the tree's, which a peer may have found.
    private fun bestKnown(treeWitness: Any?, treeObjective: Double?): Pair<Sample?, Double> {
        val shared = treeWitness as? Sample
        val takesShared = shared != null && treeObjective != null && treeObjective.isFinite() &&
            (bestSample == null || treeObjective < bestObjective)
        return if (takesShared) shared to treeObjective else bestSample to bestObjective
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
        openingConsumed = true
        opening?.close()
        opening = null
        (prepared as? FiniteBnbAdapter.OpenOutcome.Ready)?.adapter?.close()
        prepared = null
        cacheRootCuts()
        super.close()
        fallback?.close()
        fallback = null
        fallbackSolve?.close()
        fallbackSolve = null
    }
}
