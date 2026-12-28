package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

@Suppress("LongParameterList", "ReturnCount")
internal fun runNumericalSpatialBnb(
    build: SpatialBnbGraphBuild,
    bakedFinite: BakedProblem?,
    backtrack: BacktrackParams,
    sink: SolveStatsSink,
    config: SpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
    extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    stop: ExecutionControl,
    maxNodes: Long = Long.MAX_VALUE,
    externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    externalExactCutoff: () -> BigFraction? = { null },
): BnbTerminal? {
    val nodeBudget = backtrack.nodeBudget
    val remaining = minOf(maxNodes, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
    if (remaining <= 0L) {
        return BnbTerminal.Stopped(
            TerminationReason.BudgetExhausted,
            null, null, null, Double.NEGATIVE_INFINITY, null,
        )
    }
    val session = if (bakedFinite != null) {
        val s = PropagationSession(bakedFinite, stop)
        if (s.isUnsatAtRoot || s.seed(backtrack.assumptions) is PropagationResult.Unsat) {
            s.releaseRetainedState()
            return BnbTerminal.Infeasible
        }
        s
    } else {
        null
    }
    val rootCpLevel = session?.decisionLevel ?: 0
    val simplexTolerance = simplexToleranceFor(config.feasibilityTolerance)
    val adapter = SpatialBnbAdapter.open(
        graph = build.graph,
        config = config,
        witnessChecker = witnessChecker,
        solveContext = LpSolveContext.finite(true, simplexTolerance, tuning = config.lpEngineTuning),
        sink = sink,
        session = session,
        rootCpLevel = rootCpLevel,
        checkUnboundedRay = checkUnboundedRay,
        extraPrimalProposals = extraPrimalProposals,
        externalCutoff = externalCutoff,
        externalExactCutoff = externalExactCutoff,
        stop = stop,
    ) ?: run {
        session?.releaseRetainedState()
        return null
    }
    return adapter.use {
        val boundPruningTolerance = when {
            // Exact BigFraction optimality-gap checks in SpatialBnbAdapter.closesGap govern all gap pruning.
            config.optimalityTolerance != null -> 0.0
            config.absoluteGap > 0.0 -> minOf(bnbBoundPruningTolerance(simplexTolerance), config.absoluteGap)
            else -> bnbBoundPruningTolerance(simplexTolerance)
        }
        val bnbConfig = BnbConfig(
            boundPruningTolerance = boundPruningTolerance,
            integralityTolerance = config.integralityTolerance,
            preIncumbentPlungeLimit = config.tuning.spatialPreIncumbentPlungeLimit,
            dfsTieBreak = true,
            tuning = config.tuning,
        )
        val engine = BnbEngine(it, bnbConfig)
        if (nodeBudget == null && maxNodes == Long.MAX_VALUE) {
            engine.run(stop)
        } else {
            var charged = engine.stats.nodesProcessed
            fun charge() {
                if (nodeBudget != null) {
                    nodeBudget.allowance.spendWork(engine.stats.nodesProcessed - charged)
                    charged = engine.stats.nodesProcessed
                }
            }
            // Charged at every node, since other workers draw from the same budget.
            val terminal = engine.runSlice(stop, Long.MAX_VALUE, remaining) {
                charge()
                nodeBudget?.exhausted() == true
            }
            charge()
            terminal ?: BnbTerminal.Stopped(
                TerminationReason.BudgetExhausted,
                engine.incumbentObjective.takeIf { v -> v.isFinite() },
                engine.exactIncumbentObjective,
                engine.incumbentWitness,
                engine.globalDualBound,
                engine.globalExactDualBound,
            )
        }
    }
}

internal data class ExternalBnbIncumbent(
    val objective: Double,
    val exactObjective: BigFraction?,
    val witness: Sample,
)

// Resumable portfolio handle wrapping the same numerical spatial branch-and-bound engine as
// `runNumericalSpatialBnb`. Preserves open-node tree, live simplex basis, and dual bounds across
// cooperative slices; never reseeds; exposes its native `BnbTerminal` for portfolio terminal checks.
@Suppress("LongParameterList")
internal class NumericalSpatialBnbSearch(
    private val build: SpatialBnbGraphBuild,
    private val bakedFinite: BakedProblem?,
    private val backtrack: BacktrackParams,
    private val sink: SolveStatsSink,
    private val config: SpatialBnbConfig,
    private val witnessChecker: SpatialWitnessChecker,
    private val checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
    private val extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    private val lifetimeStop: ExecutionControl,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val externalExactCutoff: () -> BigFraction? = { null },
    private val readExternalIncumbent: () -> ExternalBnbIncumbent? = { null },
) : SlicePausableSearch, ReseedGuard {

    private var session: PropagationSession? = null
    private var adapter: SpatialBnbAdapter? = null
    private var engine: BnbEngine? = null
    private var initialized = false
    private var closed = false
    private var chargedNodes = 0L
    private var retainedNodes = 0L
    private var retainedLpWork = 0L
    private var bestSample: Sample? = null
    private var bestObjective = Double.POSITIVE_INFINITY
    private var pendingCallback: ((MinimizeResult.WithSample) -> Unit)? = null
    private var syncingExternal = false

    var terminal: BnbTerminal? = null
        private set
    private var result: MinimizeResult? = null
    private var solveResult: SolveResult? = null

    private val slice = SliceBudget(
        nodeCount = { engine?.stats?.nodesProcessed ?: retainedNodes },
        lpWork = { currentLpWork() },
        propagationWork = { 0L },
        ownsWorkDebt = false,
        lpWorkPerNode = config.tuning.bnbLpWorkPerNode,
    )

    override val canReseed: Boolean get() = false
    override val isDone: Boolean get() = result != null || solveResult != null
    override val work: Long get() = slice.spent()
    override val stats: SolveStats get() = sink.snapshot()

    private fun currentLpWork(): Long {
        val ad = adapter ?: return retainedLpWork
        return saturatedAdd(
            saturatedAdd(sink.lp.totalWork, ad.driver.probeLpWork),
            ad.driver.solver.pendingFloatWork,
        )
    }

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        result?.let { return it }
        check(!closed) { "numerical spatial branch-and-bound handle is closed" }
        if (pause.isCancelled() || sliceNodes == 0L) return null
        val stop = lifetimeStop.includingStop(global)
        pendingCallback = onIncumbent
        try {
            if (!initialized) {
                openIfNeeded(stop)?.let { term ->
                    terminal = term
                    return finishOptimize(term)
                }
            }
            val term = advanceSlice(stop, sliceMillis, sliceNodes, pause) ?: return null
            terminal = term
            return finishOptimize(term)
        } finally {
            pendingCallback = null
        }
    }

    internal fun runSolveSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
    ): SolveResult? {
        solveResult?.let { return it }
        check(!closed) { "numerical spatial branch-and-bound handle is closed" }
        if (sliceNodes == 0L) return null
        val stop = lifetimeStop.includingStop(global)
        if (!initialized) {
            openIfNeeded(stop)?.let { term ->
                terminal = term
                return finishSolve(term)
            }
        }
        val term = advanceSlice(stop, sliceMillis, sliceNodes, Cancellation.Never) ?: return null
        terminal = term
        return finishSolve(term)
    }

    private fun openIfNeeded(stop: ExecutionControl): BnbTerminal? {
        initialized = true
        sink.start()
        val nodeBudget = backtrack.nodeBudget
        if (nodeBudget != null && nodeBudget.decisionsLeft() <= 0L) {
            return BnbTerminal.Stopped(
                TerminationReason.BudgetExhausted,
                null, null, null, Double.NEGATIVE_INFINITY, null,
            )
        }
        if (stop()) {
            return BnbTerminal.Stopped(
                stopReason(stop),
                null, null, null, Double.NEGATIVE_INFINITY, null,
            )
        }
        val cpSession = if (bakedFinite != null) {
            val s = PropagationSession(bakedFinite, stop)
            if (s.isUnsatAtRoot || s.seed(backtrack.assumptions) is PropagationResult.Unsat) {
                s.releaseRetainedState()
                return BnbTerminal.Infeasible
            }
            s
        } else {
            null
        }
        session = cpSession
        val rootCpLevel = cpSession?.decisionLevel ?: 0
        val simplexTolerance = simplexToleranceFor(config.feasibilityTolerance)
        val opened = SpatialBnbAdapter.open(
            graph = build.graph,
            config = config,
            witnessChecker = witnessChecker,
            solveContext = LpSolveContext.finite(true, simplexTolerance, tuning = config.lpEngineTuning),
            sink = sink,
            session = cpSession,
            rootCpLevel = rootCpLevel,
            checkUnboundedRay = checkUnboundedRay,
            extraPrimalProposals = extraPrimalProposals,
            externalCutoff = externalCutoff,
            externalExactCutoff = externalExactCutoff,
            onIncumbent = { obj, _, witness ->
                val sample = witness as? Sample
                if (sample != null && obj < bestObjective) {
                    bestSample = sample
                    bestObjective = obj
                    if (!config.satisfactionOnly && !syncingExternal) {
                        pendingCallback?.invoke(
                            MinimizeResult.BestFound(sample, obj, TerminationReason.BudgetExhausted, sink.snapshot()),
                        )
                    }
                }
            },
            stop = stop,
        ) ?: run {
            cpSession?.releaseRetainedState()
            session = null
            return BnbTerminal.Stopped(
                TerminationReason.Unsupported,
                null, null, null, Double.NEGATIVE_INFINITY, null,
            )
        }
        adapter = opened
        val boundPruningTolerance = when {
            config.optimalityTolerance != null -> 0.0
            config.absoluteGap > 0.0 -> minOf(bnbBoundPruningTolerance(simplexTolerance), config.absoluteGap)
            else -> bnbBoundPruningTolerance(simplexTolerance)
        }
        val bnbConfig = BnbConfig(
            boundPruningTolerance = boundPruningTolerance,
            integralityTolerance = config.integralityTolerance,
            preIncumbentPlungeLimit = config.tuning.spatialPreIncumbentPlungeLimit,
            dfsTieBreak = true,
            preemptOnSliceDeadline = false,
            tuning = config.tuning,
        )
        val openedEngine = BnbEngine(opened, bnbConfig)
        engine = openedEngine
        syncExternalIncumbent(openedEngine)
        return null
    }

    // Adopts any tighter source-checked incumbent found by a peer arm onto B&B's own thread so
    // frontier plunging, primal heuristic cadences, open-tree pruning, and gap closure see it immediately.
    private fun syncExternalIncumbent(eng: BnbEngine) {
        if (config.satisfactionOnly) return
        val ext = readExternalIncumbent() ?: return
        val cur = eng.incumbentObjective
        val curExact = eng.exactIncumbentObjective
        val better = !cur.isFinite() ||
            (ext.exactObjective != null && curExact != null && ext.exactObjective < curExact) ||
            ext.objective < cur
        if (!better) return
        syncingExternal = true
        try {
            eng.acceptIncumbent(ext.objective, ext.exactObjective, ext.witness)
        } finally {
            syncingExternal = false
        }
    }

    private fun advanceSlice(
        stop: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
    ): BnbTerminal? {
        val eng = checkNotNull(engine)
        syncExternalIncumbent(eng)
        val nodeBudget = backtrack.nodeBudget
        if (eng.stats.nodesProcessed > 0L && nodeBudget?.exhausted() == true) {
            return stoppedTerminal(eng, TerminationReason.BudgetExhausted)
        }
        fun flushNodes() {
            val delta = eng.stats.nodesProcessed - chargedNodes
            if (delta > 0L) {
                chargedNodes = eng.stats.nodesProcessed
                nodeBudget?.allowance?.spendWork(delta)
            }
        }
        val budgetedStop = if (nodeBudget != null) {
            stop.includingStop(ExecutionControl { eng.stats.nodesProcessed > 1L && nodeBudget.exhausted() })
        } else stop
        val effectiveSliceNodes = nodeBudget?.let { nb ->
            val rem = nb.decisionsLeft().coerceAtLeast(if (eng.stats.nodesProcessed == 0L) 1L else 0L)
            if (sliceNodes < 0L) rem else minOf(sliceNodes, rem)
        } ?: sliceNodes

        slice.begin(sliceMillis, sliceNodes)
        // Spatial nodes run McCormick LP, OBBT, cuts, and primal polish; avoid mid-node LP preemption
        // so completed node work is never discarded and re-solved across slices.
        val done = eng.runSlice(
            budgetedStop,
            sliceMillis,
            effectiveSliceNodes,
            lpPause = null,
        ) {
            syncExternalIncumbent(eng)
            flushNodes()
            slice.charge()
            slice.workExpired() || pause.isCancelled()
        }
        slice.charge()
        flushNodes()
        if (done != null) return done
        if (nodeBudget?.exhausted() == true) {
            return stoppedTerminal(eng, TerminationReason.BudgetExhausted)
        }
        return null
    }

    private fun stoppedTerminal(eng: BnbEngine, reason: TerminationReason): BnbTerminal.Stopped =
        BnbTerminal.Stopped(
            reason,
            eng.incumbentObjective.takeIf { v -> v.isFinite() },
            eng.exactIncumbentObjective,
            eng.incumbentWitness,
            eng.globalDualBound,
            eng.globalExactDualBound,
        )

    private fun stopReason(stop: ExecutionControl): TerminationReason = when {
        stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        backtrack.nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }

    // Returns a non-proof scalar result so `PortfolioTerminalCheck` inspects `terminal` authoritatively.
    private fun finishOptimize(term: BnbTerminal): MinimizeResult {
        sink.stop()
        val snap = sink.snapshot()
        val sample = bestSample ?: when (term) {
            is BnbTerminal.Optimal -> term.witness as? Sample
            is BnbTerminal.ExhaustedByCutoff -> term.incumbentWitness as? Sample
            is BnbTerminal.Stopped -> term.incumbentWitness as? Sample
            else -> null
        }
        val obj = if (bestObjective.isFinite()) bestObjective else when (term) {
            is BnbTerminal.Optimal -> term.objective
            is BnbTerminal.ExhaustedByCutoff -> term.incumbentObjective ?: Double.POSITIVE_INFINITY
            is BnbTerminal.Stopped -> term.incumbentObjective ?: Double.POSITIVE_INFINITY
            else -> Double.POSITIVE_INFINITY
        }
        val reason = if (term is BnbTerminal.Stopped) term.reason else TerminationReason.BudgetExhausted
        val out = if (sample != null && obj.isFinite()) {
            MinimizeResult.BestFound(sample, obj, reason, snap)
        } else {
            MinimizeResult.Unknown(reason, snap)
        }
        result = out
        return out
    }

    private fun finishSolve(term: BnbTerminal): SolveResult {
        sink.stop()
        val snap = sink.snapshot()
        val out = when (term) {
            is BnbTerminal.Optimal -> SolveResult.Sat(term.witness as Sample, snap)
            BnbTerminal.Infeasible -> SolveResult.Unsat(stats = snap)
            is BnbTerminal.ExhaustedByCutoff -> {
                val sample = bestSample ?: term.incumbentWitness as? Sample
                if (sample != null) SolveResult.Sat(sample, snap)
                else SolveResult.Unknown(TerminationReason.SearchExhausted, snap)
            }
            is BnbTerminal.Unbounded -> SolveResult.Unknown(TerminationReason.Unsupported, snap)
            is BnbTerminal.Stopped -> {
                val sample = bestSample ?: term.incumbentWitness as? Sample
                if (sample != null) SolveResult.Sat(sample, snap)
                else SolveResult.Unknown(term.reason, snap)
            }
        }
        solveResult = out
        return out
    }

    override fun close() {
        if (closed) return
        closed = true
        sink.stop()
        engine?.let {
            retainedNodes = it.stats.nodesProcessed
            it.close()
        }
        engine = null
        adapter?.let {
            retainedLpWork = currentLpWork()
            it.close()
        }
        adapter = null
        session?.releaseRetainedState()
        session = null
    }
}

internal class NumericalSpatialBnbSolve(private val search: NumericalSpatialBnbSearch) : ResumableSolve {
    val terminal: BnbTerminal? get() = search.terminal
    override val isDone: Boolean get() = search.isDone
    override val stats: SolveStats get() = search.stats
    override val work: Long get() = search.work

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        search.runSolveSlice(global, sliceMillis, sliceNodes)

    override fun close() = search.close()
}
