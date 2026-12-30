package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.TraversalSlice
import com.eignex.klause.lp.backtrack.LpBacktrackRelaxationProvider
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.searchWork
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.cancelledWhen
import com.eignex.klause.util.earlierDeadline

internal class QuadraticTraversalCursor(
    problem: BakedProblem,
    params: BacktrackParams,
    private val sink: SolveStatsSink,
    private val nativeWork: () -> Long,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    // A repair spends the work of the neighborhood search that owns it, which settles what a turn overspends.
    repair: Boolean = false,
    private val complete: (Sample, ExecutionControl) -> RetainedArithmeticCursor<QuadraticBranchResult>,
) : AutoCloseable {
    private val lifetime = params.cancellation
    private var global = lifetime
    private var turn = ExecutionControl.Never
    private var closed = false
    private var pending: Sample? = null
    private var completion: RetainedArithmeticCursor<QuadraticBranchResult>? = null
    private val completionStop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = global()
        override fun deadline() = global.deadline()
    }
    private var terminal: SearchOutcome? = null
    private var completionWork = 0L
    private val slice: SliceBudget = SliceBudget({
        sink.search.searchWork + minOf(completionWork, Long.MAX_VALUE - sink.search.searchWork)
    }, { traversal.lpWork() }, { traversal.propagationWork() }, ownsWorkDebt = !repair)
    private val turnEnd = cancelledWhen({ earlierDeadline(slice.deadline, turn.deadline()) }) { turnEnded() }
    private val traversal: CpSatisfactionTraversal = CpSatisfactionTraversal(
        problem,
        params.copy(cancellation = if (repair) JoinedStop(lifetime) { turnEnd } else cancelledWhen({
            earlierDeadline(global.deadline(), turnEnd.deadline())
        }) { global() || turnEnded() }),
        sink, LpBacktrackRelaxationProvider(LpSolveContext.Production.copy(tuning = tuning.lpEngine)),
        propagationCancellation = if (repair) lifetime else ExecutionControl { global() },
        slice = TraversalSlice(pauses = { !global() }, beforeBranch = {
            slice.charge()
            slice.workExpired()
        }),
        tuning = tuning.backtrack,
    )
    val work: Long get() = slice.spent()
    val isDone: Boolean get() = terminal != null

    private fun turnEnded(): Boolean = slice.expired() || turn()

    // Pauses at the end of the slice, or earlier when `turnStop` fires.
    fun advance(
        cancellation: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        turnStop: ExecutionControl = ExecutionControl.Never,
        onBranch: (QuadraticBranchResult) -> Boolean,
    ): SearchOutcome? {
        check(!closed) { "quadratic traversal cursor is closed" }
        terminal?.let { return it }
        global = lifetime or cancellation
        turn = turnStop
        if (!traversal.hasRootOutcome && !slice.begin(sliceMillis, sliceNodes)) return null
        traversal.fixedCancellationCadence = slice.workBounded
        while (!global()) {
            val sample = pending
            if (sample != null) {
                if (turnEnded()) {
                    slice.noteOverspend()
                    return null
                }
                val before = nativeWork()
                val result = try {
                    val cursor = completion ?: complete(sample, completionStop).also { completion = it }
                    cursor.next()
                } finally {
                    val spent = (nativeWork() - before).coerceAtLeast(0)
                    completionWork += minOf(spent, Long.MAX_VALUE - completionWork)
                }
                if (result == null) continue
                completion = null
                pending = null
                if (!onBranch(result)) return null
            }
            when (val event = traversal.next()) {
                is SearchOutcome.Found -> pending = event.sample
                is SearchOutcome.Exhausted, is SearchOutcome.BudgetCapped -> {
                    terminal = event
                    return event
                }
                null -> {
                    slice.noteOverspend()
                    return null
                }
            }
        }
        completion?.close()
        completion = null
        pending = null
        terminal = SearchOutcome.BudgetCapped()
        return terminal
    }

    override fun close() {
        if (closed) return
        closed = true
        pending = null
        try {
            completion?.close()
        } finally {
            completion = null
            traversal.close()
        }
    }
}
