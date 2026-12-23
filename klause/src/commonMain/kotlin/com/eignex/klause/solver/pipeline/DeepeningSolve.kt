package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.ReseedGuard
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.TimeSource

/**
 * Repeats a truncated traversal under a larger truncation limit until it decides the source or its budget ends.
 *
 * Every pass is finite, so one undecidable branch cannot keep the search from the remaining ones (iterative
 * deepening, R. E. Korf, Artificial Intelligence 27(1), 1985, https://doi.org/10.1016/0004-3702(85)90084-0).
 * [deepen] raises the limit and answers whether the finished pass was truncated by it.
 */
internal class DeepeningSolve(
    private val maximumDecisions: Long,
    private val stopped: () -> Boolean,
    private val deepen: () -> Boolean,
    private val open: (decisionsLeft: Long) -> ResumableSolve,
) : ResumableSolve, ReseedGuard {
    private var pass: ResumableSolve? = open(maximumDecisions)
    private var result: SolveResult? = null
    private var finishedStats = SolveStats.EMPTY
    private var finishedWork = 0L
    private var closed = false
    override val initialWork: Long = pass?.initialWork ?: 0L

    override val isDone: Boolean get() = result != null
    override val stats: SolveStats get() = finishedStats.followedBy(pass?.stats ?: SolveStats.EMPTY)
    override val work: Long get() = saturatedAdd(finishedWork, pass?.work ?: 0L)
    override val canReseed: Boolean get() = (pass as? ReseedGuard)?.canReseed != false

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        result?.let { return it }
        check(!closed) { "deepening traversal is closed" }
        val started = TimeSource.Monotonic.markNow()
        val startWork = work
        while (true) {
            val millis = if (sliceMillis == Long.MAX_VALUE) sliceMillis
            else (sliceMillis - started.elapsedNow().inWholeMilliseconds).coerceAtLeast(0L)
            val nodes = if (sliceNodes < 0L) sliceNodes else (sliceNodes - (work - startWork)).coerceAtLeast(0L)
            val active = checkNotNull(pass)
            val verdict = active.runSlice(global, millis, nodes) ?: return null
            val decisionsLeft = maximumDecisions - stats.search.nodes.sum.toLong()
            val finished = verdict !is SolveResult.Unknown || stopped() || global() || decisionsLeft <= 0L || !deepen()
            if (finished) return finish(verdict.after(finishedStats))
            retire()
            pass = try {
                open(if (maximumDecisions == Long.MAX_VALUE) maximumDecisions else decisionsLeft)
            } catch (interrupted: SearchInitializationCancelled) {
                finishedStats = finishedStats.followedBy(interrupted.stats)
                finishedWork = saturatedAdd(finishedWork, interrupted.work)
                return finish((verdict as SolveResult.Unknown).copy(TerminationReason.Cancelled, finishedStats))
            }
        }
    }

    private fun finish(verdict: SolveResult): SolveResult = verdict.also { result = it }

    private fun retire() {
        val finished = pass ?: return
        pass = null
        finished.close()
        finishedStats = finishedStats.followedBy(finished.stats)
        finishedWork = saturatedAdd(finishedWork, finished.work)
    }

    override fun close() {
        if (closed) return
        closed = true
        pass?.close()
    }
}

/** Unsliced form of [DeepeningSolve]: each pass runs [solve] to its own end. */
internal fun solveDeepening(
    maximumDecisions: Long,
    stopped: () -> Boolean,
    deepen: () -> Boolean,
    solve: (decisionsLeft: Long) -> SolveResult,
): SolveResult {
    var finishedStats = SolveStats.EMPTY
    var decisionsLeft = maximumDecisions
    while (true) {
        val verdict = solve(decisionsLeft).after(finishedStats)
        finishedStats = verdict.stats
        if (maximumDecisions != Long.MAX_VALUE) {
            decisionsLeft = maximumDecisions - finishedStats.search.nodes.sum.toLong()
        }
        if (verdict !is SolveResult.Unknown || stopped() || decisionsLeft <= 0L || !deepen()) return verdict
    }
}

private fun SolveResult.after(earlier: SolveStats): SolveResult = when (this) {
    is SolveResult.Sat -> copy(stats = earlier.followedBy(stats))
    is SolveResult.Unsat -> copy(stats = earlier.followedBy(stats))
    is SolveResult.Unknown -> copy(stats = earlier.followedBy(stats))
}

// Passes run one after the other, so their wall times add up.
private fun SolveStats.followedBy(next: SolveStats): SolveStats = mergedWith(next).let {
    it.copy(run = it.run.copy(wallMs = run.wallMs + next.run.wallMs))
}
