package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.lp.bnb.bnbBoundPruningTolerance
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.lp.lp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.stopReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.Mutex
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

@InternalKlauseApi
data class ExternalBnbIncumbent(
    val objective: Double,
    val exactObjective: BigFraction?,
    val witness: Sample,
)

// Numerical spatial branch-and-bound over a continuous or mixed graph. A portfolio advances it by slices, never
// reseeds it, and reads its native `terminal`; a single-engine route calls `runToEnd` once.
@Suppress("LongParameterList")
@InternalKlauseApi
class NumericalSpatialBnbSearch(
    private val build: SpatialBnbGraphBuild,
    private val bakedFinite: BakedProblem?,
    private val backtrack: BacktrackParams,
    sink: SolveStatsSink,
    private val config: SpatialBnbConfig,
    private val witnessChecker: SpatialWitnessChecker,
    private val checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
    private val extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    lifetimeStop: ExecutionControl,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val externalExactCutoff: () -> BigFraction? = { null },
    private val readExternalIncumbent: () -> ExternalBnbIncumbent? = { null },
    private val scope: ExecutionScope? = null,
    private val preemptOnSliceWork: Boolean = false,
) : BnbSearchHandle<NumericalSpatialBnbAdapter>(
    sink = sink,
    lifetimeStop = if (scope == null) lifetimeStop else lifetimeStop.includingStop(
        ExecutionControl { scope.isCancelled },
    ),
    nodeBudget = backtrack.nodeBudget,
    lpWorkPerNode = config.tuning.bnbLpWorkPerNode,
), ReseedGuard {

    private val discrete = build.graph.columns.any { it.kind != BnbColumnKind.REAL && it.lower < it.upper }
    private var syncingExternal = false
    private val helperStats = mutableListOf<SolveStatsSink>()
    private val checking = Mutex(scope != null)

    override val canReseed: Boolean get() = false
    val helperSnapshot: SolveStats get() = helperStats.fold(SolveStats.EMPTY) { total, local ->
        total.mergedWith(local.snapshot())
    }
    override val stats: SolveStats get() = sink.snapshot().mergedWith(helperSnapshot)

    // One unlimited slice for a caller that owns the sink and reads the terminal itself; null when the graph has no
    // relaxation. A node budget that peers drain stops this search between nodes, never inside one.
    fun runToEnd(maxNodes: Long = Long.MAX_VALUE): BnbTerminal? {
        val remaining = minOf(maxNodes, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
        if (remaining <= 0L) return stopped(TerminationReason.BudgetExhausted)
        buildTree(lifetimeStop)?.let { return if (it is BnbTerminal.Stopped) null else it }
        val tree = checkNotNull(engine)
        workers?.let { group ->
            return advanceWorkers(group, lifetimeStop, Cancellation.Never, remaining) { false } ?: budgetTerminal(tree)
        }
        if (nodeBudget == null && maxNodes == Long.MAX_VALUE) return tree.run(lifetimeStop)
        val reached = tree.runSlice(lifetimeStop, sliceNodes = remaining) {
            chargeNodes(tree)
            nodeBudget?.exhausted() == true
        }
        chargeNodes(tree)
        return reached ?: budgetTerminal(tree)
    }

    override fun openTree(stop: ExecutionControl): BnbTerminal? = when {
        nodeBudget?.exhausted() == true -> stopped(TerminationReason.BudgetExhausted)
        stop() -> stopped(nodeBudget.stopReason(stop))
        else -> buildTree(stop)
    }

    private fun buildTree(stop: ExecutionControl): BnbTerminal? {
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
        val simplexTolerance = simplexToleranceFor(config.feasibilityTolerance)
        val opened = openAdapter(session, sink, stop) ?: return stopped(TerminationReason.Unsupported)
        // Exact BigFraction optimality-gap checks in NumericalSpatialBnbAdapter.closesGap govern all gap pruning.
        val boundPruningTolerance =
            if (config.optimalityTolerance != null) 0.0 else bnbBoundPruningTolerance(simplexTolerance)
        val bnbConfig = BnbConfig(
            boundPruningTolerance = boundPruningTolerance,
            integralityTolerance = config.integralityTolerance,
            preIncumbentPlungeLimit = config.tuning.spatialPreIncumbentPlungeLimit,
            preserveInitialPlunge = discrete,
            dfsTieBreak = true,
            // Finish a spatial node before pausing so OBBT, cuts and polish are retained, unless the caller
            // requests cooperative mid-LP slice preemption (e.g. work-capped ALNS repair subproblems).
            preemptOnSliceDeadline = preemptOnSliceWork,
            tuning = config.tuning,
        )
        if (scope == null) {
            // Continuous repairs can find a witness at the root while envelope gaps are still wide.
            // Keep the warm basis down the same path until the ordinary spatial plunge ends.
            val sequential = if (discrete) bnbConfig else bnbConfig.copy(
                plungeLimit = bnbConfig.preIncumbentPlungeLimit,
            )
            attach(opened) { BnbEngine(opened, sequential) }
        } else {
            val warmStartNodes = minOf(
                (nodeBudget?.limit ?: 0L) / config.tuning.spatialWarmStartDivisor,
                scope.parallelism.toLong() * bnbConfig.preIncumbentPlungeLimit,
            )
            attach(BnbWorkers(bnbConfig, scope, warmStartNodes = warmStartNodes) { index, _ ->
                if (index == 0) opened else openHelper()
            })
        }
        return null
    }

    private fun openHelper(): NumericalSpatialBnbAdapter? {
        val local = SolveStatsSink(sink.backend, LpRoute.STANDALONE)
        val session = bakedFinite?.let { PropagationSession(it, lifetimeStop) }
        if (session != null && (session.isUnsatAtRoot ||
                session.seed(backtrack.assumptions) is PropagationResult.Unsat)
        ) {
            session.releaseRetainedState()
            return null
        }
        return openAdapter(session, local, lifetimeStop)?.also { helperStats += local }
    }

    private fun adapterConfig(): SpatialBnbConfig {
        val tuning = config.tuning
        if (scope != null || discrete) return config
        if (tuning.nodeLpCompactRetiredRows != BnbTuning.DEFAULT.nodeLpCompactRetiredRows) return config
        // Rebuilding a spatial basis touches every column. Amortize that cost over at least one retired
        // row per column. The driver still compacts as soon as retired rows occupy half the layout.
        val threshold = maxOf(tuning.nodeLpCompactRetiredRows, build.graph.numColumns)
        return config.copy(tuning = tuning.copy(nodeLpCompactRetiredRows = threshold))
    }

    private fun openAdapter(
        session: PropagationSession?,
        local: SolveStatsSink,
        stop: ExecutionControl,
    ): NumericalSpatialBnbAdapter? {
        val simplexTolerance = simplexToleranceFor(config.feasibilityTolerance)
        return NumericalSpatialBnbAdapter.open(
            graph = build.graph,
            config = adapterConfig(),
            witnessChecker = SpatialWitnessChecker { point, exact, token ->
                checking.withLock { witnessChecker.check(point, exact, token) }
            },
            solveContext = LpFloatSolveContext.numerical(simplexTolerance, tuning = config.lpEngineTuning),
            sink = local,
            session = session,
            rootCpLevel = session?.decisionLevel ?: 0,
            checkUnboundedRay = checkUnboundedRay?.let { check ->
                { point, ray, token -> checking.withLock { check(point, ray, token) } }
            },
            extraPrimalProposals = extraPrimalProposals,
            externalCutoff = externalCutoff,
            externalExactCutoff = externalExactCutoff,
            onIncumbent = if (scope != null) null else { objective, _, witness ->
                val sample = witness as? Sample
                if (sample != null && keepIfBetter(sample, objective) && !config.satisfactionOnly && !syncingExternal) {
                    publishIncumbent(sample, objective)
                }
            },
            stop = stop,
        ) ?: run {
            session?.releaseRetainedState()
            null
        }
    }

    // Adopts any tighter source-checked incumbent found by a peer arm onto B&B's own thread so
    // frontier plunging, primal heuristic cadences, open-tree pruning, and gap closure see it immediately.
    override fun syncPeers(engine: BnbEngine) {
        if (config.satisfactionOnly) return
        val ext = readExternalIncumbent() ?: return
        val cur = engine.incumbentObjective
        val curExact = engine.exactIncumbentObjective
        val better = !cur.isFinite() ||
            (ext.exactObjective != null && curExact != null && ext.exactObjective < curExact) ||
            ext.objective < cur
        if (!better) return
        syncingExternal = true
        try {
            if (engine.acceptIncumbent(ext.objective, ext.exactObjective, ext.witness) && scope != null) {
                keepIfBetter(ext.witness, ext.objective)
            }
        } finally {
            syncingExternal = false
        }
    }

    override fun lpPause(sliceNodes: Long, pause: Cancellation): (() -> Boolean)? {
        if (!preemptOnSliceWork) return null
        val lpStart = adapter?.let(::lpWork) ?: 0L
        val lpPerNode = config.tuning.bnbLpWorkPerNode
        val lpAllowance = if (sliceNodes > 0L) {
            sliceNodes.coerceAtMost(Long.MAX_VALUE / lpPerNode) * lpPerNode
        } else 0L
        return {
            pause.isCancelled() ||
                (lpAllowance > 0L && ((adapter?.let(::lpWork) ?: 0L) - lpStart) >= lpAllowance)
        }
    }

    override fun lpWork(adapter: NumericalSpatialBnbAdapter): Long {
        fun work(local: SolveStatsSink, owner: NumericalSpatialBnbAdapter) = saturatedAdd(
            saturatedAdd(local.lp.totalWork, owner.driver.probeLpWork), owner.driver.solver.pendingFloatWork,
        )
        val lanes = workers?.lanes ?: return work(sink, adapter)
        return helperStats.foldIndexed(work(sink, adapter)) { index, total, local ->
            saturatedAdd(total, work(local, lanes[index + 1].adapter))
        }
    }

    override fun solveVerdict(terminal: BnbTerminal, stop: ExecutionControl): SolveResult {
        sink.stop()
        return super.solveVerdict(terminal, stop)
    }

    // Returns a non-proof scalar result so `PortfolioTerminalCheck` inspects `terminal` authoritatively.
    override fun minimizeVerdict(terminal: BnbTerminal, stop: ExecutionControl): MinimizeResult {
        sink.stop()
        val snap = stats
        val sample = bestSample ?: when (terminal) {
            is BnbTerminal.Optimal -> terminal.witness as? Sample
            is BnbTerminal.ExhaustedByCutoff -> terminal.incumbentWitness as? Sample
            is BnbTerminal.Stopped -> terminal.incumbentWitness as? Sample
            else -> null
        }
        val obj = if (bestObjective.isFinite()) bestObjective else when (terminal) {
            is BnbTerminal.Optimal -> terminal.objective
            is BnbTerminal.ExhaustedByCutoff -> terminal.incumbentObjective ?: Double.POSITIVE_INFINITY
            is BnbTerminal.Stopped -> terminal.incumbentObjective ?: Double.POSITIVE_INFINITY
            else -> Double.POSITIVE_INFINITY
        }
        val reason = if (terminal is BnbTerminal.Stopped) terminal.reason else TerminationReason.BudgetExhausted
        return unproved(sample, obj, reason, snap)
    }
}
