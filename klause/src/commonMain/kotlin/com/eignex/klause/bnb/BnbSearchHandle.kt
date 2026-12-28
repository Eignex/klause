package com.eignex.klause.bnb

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

// The life cycle of one resumable search over a `BnbEngine`. The first slice opens the tree, every slice advances it
// under the slice and node budgets, and the first terminal becomes the verdict later slices repeat. A search
// supplies how its tree opens, what the tree exchanges with peers, and what a terminal means.
internal abstract class BnbSearchHandle<A>(
    protected val sink: SolveStatsSink,
    protected val lifetimeStop: ExecutionControl,
    protected val nodeBudget: NodeBudget?,
    lpWorkPerNode: Long,
    // Whether a slice without nodes still opens the tree, after which the pause is read again.
    private val opensOnEmptySlice: Boolean = false,
) : SlicePausableSearch where A : BnbNodeAdapter, A : AutoCloseable {
    protected var adapter: A? = null
        private set
    protected var engine: BnbEngine? = null
        private set
    protected var workers: BnbWorkers<A>? = null
        private set
    private var retainedNodes = 0L
    protected val processedNodes: Long
        get() = workers?.lanes?.sumOf { it.engine.stats.nodesProcessed } ?: treeStats?.nodesProcessed ?: retainedNodes

    // Outlives the engine, so counters stay readable after closing.
    protected var treeStats: BnbStats? = null
        private set
    protected var bestSample: Sample? = null
        private set
    protected var bestObjective: Double = Double.POSITIVE_INFINITY
        private set
    var terminal: BnbTerminal? = null
        private set

    private var started = false
    private var resumed = false
    private var closed = false
    private var chargedNodes = 0L
    private var retainedLpWork = 0L
    private var retainedPropagationWork = 0L
    private var result: MinimizeResult? = null
    private var solveResult: SolveResult? = null
    private var pendingCallback: ((MinimizeResult.WithSample) -> Unit)? = null
    private val slice = SliceBudget(
        nodeCount = { processedNodes },
        lpWork = { adapter?.let(::lpWork) ?: retainedLpWork },
        propagationWork = { adapter?.let(::propagationWork) ?: retainedPropagationWork },
        ownsWorkDebt = false,
        lpWorkPerNode = lpWorkPerNode,
    )

    override val isDone: Boolean get() = result != null || solveResult != null
    override val work: Long get() = slice.spent()

    // Attaches the tree, or returns the terminal that opening alone reached. Attaching nothing delegates every slice.
    protected abstract fun openTree(stop: ExecutionControl): BnbTerminal?
    protected abstract fun lpWork(adapter: A): Long
    protected open fun propagationWork(adapter: A): Long = 0L
    protected abstract fun minimizeVerdict(terminal: BnbTerminal, stop: ExecutionControl): MinimizeResult

    // Runs before a slice and after each of its nodes.
    protected open fun syncPeers(engine: BnbEngine) = Unit
    protected open fun onSliceResume(stop: ExecutionControl) = Unit
    protected open fun onSlicePause() = Unit

    // Pauses inside a node LP; null finishes every node a slice starts.
    protected open fun lpPause(sliceNodes: Long, pause: Cancellation): (() -> Boolean)? = null
    protected open fun stoppedReason(terminal: BnbTerminal.Stopped, stop: ExecutionControl) = terminal.reason

    protected open fun budgetTerminal(engine: BnbEngine): BnbTerminal.Stopped = BnbTerminal.Stopped(
        TerminationReason.BudgetExhausted,
        engine.incumbentObjective.takeIf { it.isFinite() },
        engine.exactIncumbentObjective,
        engine.incumbentWitness,
        engine.globalDualBound,
        engine.globalExactDualBound,
    )

    protected open fun delegateSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = error("the branch-and-bound tree did not open")

    protected open fun delegateSolveSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
    ): SolveResult? = error("the branch-and-bound tree did not open")

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        result?.let { return it }
        pendingCallback = onIncumbent
        try {
            return advance(
                global, sliceMillis, sliceNodes, pause, ::minimizeVerdict,
            ) { delegateSlice(global, sliceMillis, sliceNodes, pause, onIncumbent) }?.also { result = it }
        } finally {
            pendingCallback = null
        }
    }

    open fun runSolveSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        solveResult?.let { return it }
        return advance(
            global, sliceMillis, sliceNodes, Cancellation.Never, ::solveVerdict,
        ) { delegateSolveSlice(global, sliceMillis, sliceNodes) }?.also { solveResult = it }
    }

    private fun <R : Any> advance(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        answer: (BnbTerminal, ExecutionControl) -> R,
        delegate: () -> R?,
    ): R? {
        check(!closed) { "cannot advance a closed branch-and-bound search" }
        if (pause.isCancelled() || (sliceNodes == 0L && !opensOnEmptySlice)) return null
        val stop = lifetimeStop.includingStop(global)
        val reached = openOnce(stop) ?: run {
            val tree = engine ?: return delegate()
            if (opensOnEmptySlice && (pause.isCancelled() || sliceNodes == 0L)) return null
            advanceTree(tree, stop, sliceMillis, sliceNodes, pause) ?: return null
        }
        terminal = reached
        return answer(reached, stop)
    }

    private fun openOnce(stop: ExecutionControl): BnbTerminal? {
        if (started) return null
        started = true
        sink.start()
        return openTree(stop)
    }

    private fun advanceTree(
        tree: BnbEngine,
        stop: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
    ): BnbTerminal? {
        syncPeers(tree)
        if (processedNodes > 0L && nodeBudget?.exhausted() == true) return budgetTerminal(tree)
        if (resumed) onSliceResume(stop)
        resumed = true
        val group = workers
        if (group != null) {
            if (!slice.begin(sliceMillis, sliceNodes)) return null
            val reached = advanceWorkers(group, stop, pause) { slice.expired() }
            if (reached == null) onSlicePause()
            return reached
        }
        // Always allow the root node (node 1, 0 search branches) even if a peer exhausted the node budget.
        val budgetedStop = if (nodeBudget != null) {
            stop.includingStop(ExecutionControl { tree.stats.nodesProcessed > 1L && nodeBudget.exhausted() })
        } else stop
        val effectiveSliceNodes = nodeBudget?.let { budget ->
            val remaining = budget.decisionsLeft().coerceAtLeast(if (tree.stats.nodesProcessed == 0L) 1L else 0L)
            if (sliceNodes < 0L) remaining else minOf(sliceNodes, remaining)
        } ?: sliceNodes

        slice.begin(sliceMillis, sliceNodes)
        val reached = tree.runSlice(budgetedStop, sliceMillis, effectiveSliceNodes, lpPause(sliceNodes, pause)) {
            syncPeers(tree)
            chargeNodes(tree)
            slice.charge()
            slice.workExpired() || pause.isCancelled()
        }
        slice.charge()
        chargeNodes(tree)
        if (reached != null) return reached
        if (nodeBudget?.exhausted() == true) return budgetTerminal(tree)
        onSlicePause()
        return null
    }

    // The coordinator reads the counters and publishes improvements only after joining every lane.
    protected fun advanceWorkers(
        group: BnbWorkers<A>,
        stop: ExecutionControl,
        pause: Cancellation,
        maxNodes: Long = Long.MAX_VALUE,
        expired: () -> Boolean,
    ): BnbTerminal? {
        val tree = checkNotNull(engine)
        val start = processedNodes
        do {
            val remaining = minOf(
                maxNodes - (processedNodes - start),
                nodeBudget?.decisionsLeft() ?: Long.MAX_VALUE,
                if (slice.workBounded) slice.remainingNodes() else Long.MAX_VALUE,
            )
            if (remaining <= 0L) return if (nodeBudget?.exhausted() == true) budgetTerminal(tree) else null
            val reached = try {
                group.advance(stop, expired = { true }, widthLimit = remaining)
            } finally {
                chargeNodes(tree)
                slice.charge()
            }
            val sample = tree.incumbentWitness as? Sample
            if (sample != null && keepIfBetter(sample, tree.incumbentObjective)) {
                publishIncumbent(sample, tree.incumbentObjective)
            }
            if (reached != null) return reached
            syncPeers(tree)
        } while (!expired() && !pause.isCancelled())
        return if (nodeBudget?.exhausted() == true) budgetTerminal(tree) else null
    }

    // Charged at every node or joined wave, since other workers draw from the same budget.
    protected fun chargeNodes(tree: BnbEngine) {
        val total = if (workers == null) tree.stats.nodesProcessed else processedNodes
        val delta = total - chargedNodes
        if (delta <= 0L) return
        chargedNodes = total
        nodeBudget?.allowance?.spendWork(delta)
    }

    // The adapter is owned from here, so closing releases it even when creating the engine fails.
    protected fun attach(opened: A, createEngine: () -> BnbEngine) {
        adapter = opened
        engine = createEngine().also { treeStats = it.stats }
    }

    protected fun attach(group: BnbWorkers<A>) {
        val first = group.openLane()
        workers = group
        adapter = first.adapter
        engine = first.engine
    }

    protected fun keepIfBetter(sample: Sample, objective: Double): Boolean {
        val better = objective < bestObjective
        if (better) {
            bestSample = sample
            bestObjective = objective
        }
        return better
    }

    protected fun publishIncumbent(sample: Sample, objective: Double) {
        pendingCallback?.invoke(
            MinimizeResult.BestFound(sample, objective, TerminationReason.BudgetExhausted, stats),
        )
    }

    protected fun unproved(
        sample: Sample?, objective: Double, reason: TerminationReason, stats: SolveStats,
    ): MinimizeResult =
        if (sample != null && objective.isFinite()) MinimizeResult.BestFound(sample, objective, reason, stats)
        else MinimizeResult.Unknown(reason, stats)

    protected open fun solveVerdict(terminal: BnbTerminal, stop: ExecutionControl): SolveResult {
        val snapshot = stats
        fun satisfied(witness: Any?, reason: TerminationReason): SolveResult {
            val sample = bestSample ?: witness as? Sample
            return if (sample != null) SolveResult.Sat(sample, snapshot) else SolveResult.Unknown(reason, snapshot)
        }
        return when (terminal) {
            is BnbTerminal.Optimal -> SolveResult.Sat(terminal.witness as Sample, snapshot)
            BnbTerminal.Infeasible -> SolveResult.Unsat(stats = snapshot)
            is BnbTerminal.ExhaustedByCutoff ->
                satisfied(terminal.incumbentWitness, TerminationReason.SearchExhausted)
            is BnbTerminal.Unbounded -> SolveResult.Unknown(TerminationReason.Unsupported, snapshot)
            is BnbTerminal.Stopped -> satisfied(terminal.incumbentWitness, stoppedReason(terminal, stop))
        }
    }

    protected fun stopped(reason: TerminationReason) =
        BnbTerminal.Stopped(reason, null, null, null, Double.NEGATIVE_INFINITY, null)

    protected fun stopReason(stop: ExecutionControl): TerminationReason = when {
        stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }

    override fun close() {
        if (closed) return
        closed = true
        if (started) sink.stop()
        val group = workers
        retainedNodes = processedNodes
        if (group == null) engine?.close()
        engine = null
        adapter?.let {
            retainedLpWork = lpWork(it)
            retainedPropagationWork = propagationWork(it)
            if (group == null) it.close() else group.close()
        }
        workers = null
        adapter = null
    }
}

// Satisfaction view of a branch-and-bound search opened without an objective.
internal class BnbSolve(private val search: BnbSearchHandle<*>) : ResumableSolve {
    override val isDone: Boolean get() = search.isDone
    override val stats: SolveStats get() = search.stats
    override val work: Long get() = search.work

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        search.runSolveSlice(global, sliceMillis, sliceNodes)

    override fun close() = search.close()
}
