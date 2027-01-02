package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.TraversalSlice
import com.eignex.klause.lp.bounding.exactLpBacktrackRelaxationProvider
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.SliceControl
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.RetainedArithmeticCursor
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.numbers.saturatedAdd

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
    private var closed = false
    private var terminal: SearchOutcome? = null
    private var completionWork = 0L
    private var branchCallback: (QuadraticBranchResult) -> Boolean = { true }
    private val slice: SliceBudget = SliceBudget(
        { saturatedAdd(sink.search.nodeCount, completionWork) },
        { traversal.lpWork() },
        { traversal.propagationWork() },
        ownsWorkDebt = !repair,
    )
    private val control = SliceControl(
        params.cancellation,
        slice,
        lifetime = params.cancellation,
        forwardAccounting = repair,
        bindGlobal = false,
    )
    private val traversal: CpSatisfactionTraversal = CpSatisfactionTraversal(
        problem,
        params.copy(cancellation = control.sliceEnd),
        sink,
        exactLpBacktrackRelaxationProvider(
            LpSolveContext.Production.copy(tuning = tuning.lpEngine),
            realArithmetic = ::TranscendentalArithmetic,
        ),
        propagationCancellation = control.runEnd,
        slice = TraversalSlice(pauses = { !control.solveCancelled() }, beforeBranch = {
            slice.charge()
            slice.workExpired()
        }),
        tuning = tuning.backtrack,
    )
    private val cursor = WorkCursor<SearchOutcome> {
        while (!control.solveCancelled()) {
            when (val event = traversal.next()) {
                is SearchOutcome.Found -> {
                    val branch = completeBranch(event.sample) ?: return@WorkCursor SearchOutcome.BudgetCapped()
                    if (!branchCallback(branch)) pauseAt(0L)
                }
                is SearchOutcome.Exhausted, is SearchOutcome.BudgetCapped -> return@WorkCursor event
                null -> pauseAt(0L)
            }
        }
        SearchOutcome.BudgetCapped()
    }
    val work: Long get() = slice.spent()
    val isDone: Boolean get() = terminal != null

    private suspend fun WorkCursor<SearchOutcome>.completeBranch(sample: Sample): QuadraticBranchResult? {
        if (control.sliceExpired()) pauseAt(0L)
        if (control.solveCancelled()) return null
        return complete(sample, control.runEnd).use { completion ->
            var done: QuadraticBranchResult? = null
            while (done == null && !control.solveCancelled()) {
                val before = nativeWork()
                done = try {
                    completion.next()
                } finally {
                    completionWork = saturatedAdd(completionWork, (nativeWork() - before).coerceAtLeast(0L))
                }
                if (done == null && !control.solveCancelled() && control.sliceExpired()) pauseAt(0L)
            }
            done
        }
    }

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
        if (!control.beginTurn(
                cancellation, sliceMillis, sliceNodes, turnStop, skipBudget = traversal.hasRootOutcome,
            )
        ) {
            return null
        }
        traversal.fixedCancellationCadence = slice.workBounded
        branchCallback = onBranch
        try {
            return when (val step = cursor.advance()) {
                WorkStep.Paused -> {
                    slice.noteOverspend()
                    null
                }
                is WorkStep.Completed -> step.value.also { terminal = it }
            }
        } finally {
            branchCallback = { true }
            control.clearPause()
        }
    }

    override fun close() {
        if (closed) return
        closed = true
        try {
            cursor.close()
        } finally {
            traversal.close()
        }
    }
}
