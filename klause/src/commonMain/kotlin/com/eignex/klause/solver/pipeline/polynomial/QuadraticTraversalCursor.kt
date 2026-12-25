package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.backtrack.TraversalSlice
import com.eignex.klause.backtrack.searchWork
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.cancelledWhen

internal class QuadraticTraversalCursor(
    problem: BakedProblem,
    params: BacktrackParams,
    private val sink: SolveStatsSink,
    private val nativeWork: () -> Long,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val complete: (Sample, ExecutionControl) -> RetainedArithmeticCursor<QuadraticBranchResult>,
) : AutoCloseable {
    private val lifetime = params.cancellation
    private var global = lifetime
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
    }, { traversal.lpWork() }, { traversal.propagationWork() })
    private val traversal: CpSatisfactionTraversal = CpSatisfactionTraversal(
        problem,
        params.copy(cancellation = cancelledWhen({
            listOfNotNull(global.deadline(), slice.deadline).minOrNull()
        }) { global() || slice.expired() }),
        sink, LpSolveContext.Production.copy(tuning = lpEngineTuning),
        propagationCancellation = ExecutionControl { global() },
        slice = TraversalSlice(pauses = { !global() }, beforeBranch = {
            slice.charge()
            slice.workExpired()
        }),
        tuning = backtrackTuning,
    )
    val work: Long get() = slice.spent()
    val isDone: Boolean get() = terminal != null

    fun advance(
        cancellation: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onBranch: (QuadraticBranchResult) -> Boolean,
    ): SearchOutcome? {
        check(!closed) { "quadratic traversal cursor is closed" }
        terminal?.let { return it }
        global = lifetime or cancellation
        if (!traversal.hasRootOutcome && !slice.begin(sliceMillis, sliceNodes)) return null
        traversal.fixedCancellationCadence = slice.workBounded
        while (!global()) {
            val sample = pending
            if (sample != null) {
                if (slice.expired()) {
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
