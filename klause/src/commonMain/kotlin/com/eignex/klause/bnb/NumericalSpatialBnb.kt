package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.ReseedGuard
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
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

internal data class ExternalBnbIncumbent(
    val objective: Double,
    val exactObjective: BigFraction?,
    val witness: Sample,
)

// Numerical spatial branch-and-bound over a continuous or mixed graph. A portfolio advances it by slices, never
// reseeds it, and reads its native `terminal`; a single-engine route calls `runToEnd` once.
@Suppress("LongParameterList")
internal class NumericalSpatialBnbSearch(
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
) : BnbSearchHandle<SpatialBnbAdapter>(
    sink = sink,
    lifetimeStop = lifetimeStop,
    nodeBudget = backtrack.nodeBudget,
    lpWorkPerNode = config.tuning.bnbLpWorkPerNode,
), ReseedGuard {

    private var syncingExternal = false

    override val canReseed: Boolean get() = false
    override val stats: SolveStats get() = sink.snapshot()

    // One unlimited slice for a caller that owns the sink and reads the terminal itself; null when the graph has no
    // relaxation. A node budget that peers drain stops this search between nodes, never inside one.
    fun runToEnd(maxNodes: Long = Long.MAX_VALUE): BnbTerminal? {
        val remaining = minOf(maxNodes, nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE)
        if (remaining <= 0L) return stopped(TerminationReason.BudgetExhausted)
        buildTree(lifetimeStop)?.let { return if (it is BnbTerminal.Stopped) null else it }
        val tree = checkNotNull(engine)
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
        stop() -> stopped(stopReason(stop))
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
        val opened = SpatialBnbAdapter.open(
            graph = build.graph,
            config = config,
            witnessChecker = witnessChecker,
            solveContext = LpSolveContext.finite(true, simplexTolerance, tuning = config.lpEngineTuning),
            sink = sink,
            session = session,
            rootCpLevel = session?.decisionLevel ?: 0,
            checkUnboundedRay = checkUnboundedRay,
            extraPrimalProposals = extraPrimalProposals,
            externalCutoff = externalCutoff,
            externalExactCutoff = externalExactCutoff,
            onIncumbent = { objective, _, witness ->
                val sample = witness as? Sample
                if (sample != null && keepIfBetter(sample, objective) && !config.satisfactionOnly && !syncingExternal) {
                    publishIncumbent(sample, objective)
                }
            },
            stop = stop,
        ) ?: run {
            session?.releaseRetainedState()
            return stopped(TerminationReason.Unsupported)
        }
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
            // Spatial nodes run McCormick LP, OBBT, cuts, and primal polish; avoid mid-node LP preemption
            // so completed node work is never discarded and re-solved across slices.
            preemptOnSliceDeadline = false,
            tuning = config.tuning,
        )
        attach(opened) { BnbEngine(opened, bnbConfig) }
        return null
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
            engine.acceptIncumbent(ext.objective, ext.exactObjective, ext.witness)
        } finally {
            syncingExternal = false
        }
    }

    override fun lpWork(adapter: SpatialBnbAdapter): Long = saturatedAdd(
        saturatedAdd(sink.lp.totalWork, adapter.driver.probeLpWork),
        adapter.driver.solver.pendingFloatWork,
    )

    override fun solveVerdict(terminal: BnbTerminal, stop: ExecutionControl): SolveResult {
        sink.stop()
        return super.solveVerdict(terminal, stop)
    }

    // Returns a non-proof scalar result so `PortfolioTerminalCheck` inspects `terminal` authoritatively.
    override fun minimizeVerdict(terminal: BnbTerminal, stop: ExecutionControl): MinimizeResult {
        sink.stop()
        val snap = sink.snapshot()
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
        return if (sample != null && obj.isFinite()) {
            MinimizeResult.BestFound(sample, obj, reason, snap)
        } else {
            MinimizeResult.Unknown(reason, snap)
        }
    }
}
