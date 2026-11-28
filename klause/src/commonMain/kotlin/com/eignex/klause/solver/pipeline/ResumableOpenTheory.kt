package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.SearchStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.klause.util.followStopControl
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

/**
 * An open theory search advanced a slice at a time, its decision stack, learned clauses and theory state kept
 * between slices, for a portfolio to schedule beside local search.
 *
 * Setup — preparation, bound closing and the root — runs whole in the first slice: cut short it would decide
 * nothing and have to start over, and one longer than every slice would then never finish. After it a slice ends
 * only at a branch, once its [OpenTheoryWorkStats.openWork][com.eignex.klause.solver.result.OpenTheoryWorkStats.openWork]
 * share or its time is spent and at least one branch was expanded in it, so a theory check is never cut by a slice
 * and every slice moves the search. The global token passed to each [runSlice] stops it for good.
 *
 * [state] is the solve-wide state the run charges its work and statistics to, shared when several runs make up one
 * solve.
 */
internal class ResumableOpenTheory(
    private val engine: OpenTheoryEngine,
    private val params: TheoryParams,
    private val state: OpenTheorySolveState = OpenTheorySolveState(params),
) : AutoCloseable {
    private var globalToken: ExecutionControl = ExecutionControl.Never
    private var sliceEndWork = Long.MAX_VALUE
    private var sliceEnd: ComparableTimeMark? = null
    private var expandedThisSlice = false
    private var run: OpenTheoryEngine.OpenTheoryRun? = null
    private var verdict: OpenTheoryResult? = null
    private var preparationStats: PresolveStats? = null

    private val pausing = object : SearchNodePolicy {
        override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
            if (expandedThisSlice && !globalToken() && sliceSpent()) return SearchNodeDisposition.Pause
            expandedThisSlice = true
            return SearchNodeDisposition.Expand
        }
    }

    private fun sliceSpent(): Boolean = state.work.spent >= sliceEndWork || sliceEnd?.hasPassedNow() == true

    /** Whether the search has reached its verdict. */
    val isDone: Boolean get() = verdict != null

    /** Work spent so far on [state], in `openWork` units. */
    val work: Long get() = state.work.spent

    /** The search's root fixings and glue clauses so far, counted over [state]. */
    val progress: SearchStats get() = state.progress(run?.session)

    /** The verdict's stats once decided, else retained preparation and live work and progress counters. */
    val stats: SolveStats get() = verdict?.stats ?: SolveStats(
        presolve = preparationStats, openTheory = state.work.snapshot(), search = progress,
    )

    /**
     * Advance until a verdict, [global] firing, or the slice ending: after [sliceWork] `openWork` units when
     * non-negative, or after [sliceMillis], whichever comes first. The verdict once there is one, else null with
     * the search paused.
     */
    fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceWork: Long): OpenTheoryResult? {
        verdict?.let { return it }
        val before = work
        val started = TimeSource.Monotonic.markNow()
        var openingNanos = 0L
        return try {
            runObservedSlice(global, sliceMillis, sliceWork) { openingNanos = it }
        } finally {
            val elapsed = started.elapsedNow().inWholeNanoseconds
            println("; phase9-slice ${hashCode()} $sliceMillis $sliceWork ${work - before} " +
                "$elapsed $openingNanos ${verdict != null}")
        }
    }

    private inline fun runObservedSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceWork: Long,
        recordOpening: (Long) -> Unit,
    ): OpenTheoryResult? {
        globalToken = global.bindStopControl()
        sliceEndWork = if (sliceWork >= 0L) state.work.spent + sliceWork else Long.MAX_VALUE
        sliceEnd =
            if (sliceMillis == Long.MAX_VALUE) null else TimeSource.Monotonic.markNow() + sliceMillis.milliseconds
        expandedThisSlice = false
        val current = run ?: when (val begun = kotlin.run {
            val opening = TimeSource.Monotonic.markNow()
            begin().also { recordOpening(opening.elapsedNow().inWholeNanoseconds) }
        }) {
            is OpenTheoryStart.Decided -> return decide(begun.result)
            is OpenTheoryStart.Running -> begun.run.also {
                preparationStats = it.preparationStats
                run = it
            }
        }
        val result = current.advance() ?: return null
        return decide(result)
    }

    private fun begin(): OpenTheoryStart {
        val stop = followStopControl { globalToken }
        return engine.begin(params.copy(cancellation = params.cancellation or stop), state, pausing)
    }

    private fun decide(result: OpenTheoryResult): OpenTheoryResult {
        verdict = result
        close()
        return result
    }

    override fun close() {
        val current = run ?: return
        try {
            if (verdict == null) state.capture(current.session)
            current.close()
        } finally {
            run = null
        }
    }
}
