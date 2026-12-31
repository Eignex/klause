package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.LEADING_SEARCH_SHARE
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.SliceControl
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.smt.SmtCheckCounts
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// The turns a portfolio worker gives its session, with the stop, the limits and the completed points of that worker.
internal class SmtSessionHost(
    val live: SmtLiveSession,
    private val params: TheoryParams,
    private val completion: SourcePointCompletion,
) : AutoCloseable {
    // A session that ran before this worker brings its own counts, which are reported there.
    private val countsBefore = live.counts
    private val workBefore = live.nodeWork
    private val decisions = SliceControl(
        ExecutionControl.Never,
        SliceBudget({ live.nodeWork }, { 0L }, ownsWorkDebt = false),
        lifetime = ExecutionControl.Never,
        bindGlobal = false,
    )
    val stop: ExecutionControl = params.cancellation or params.timeout or decisions.runEnd

    // The end of the share of a session that had no opening turn. Its steps end there, as those of an opening turn do.
    // A slice that starts later runs its steps to their end, so a long one is finished all the same.
    private val shareEnd = if (live.opening != null) null
    else (params.cancellation or params.timeout).shorten(LEADING_SEARCH_SHARE)
    private var cut = ExecutionControl.Never
    private val limited = if (params.openWorkLimit == Long.MAX_VALUE) stop
    else stop or ExecutionControl { live.nodeWork >= params.openWorkLimit }
    private val pause: () -> Boolean = { decisions.pausesBeforeDecision() || (live.isLowered && outOfDecisions) }
    private var began: ComparableTimeMark = TimeSource.Monotonic.markNow()
    private var sliceMillis = Long.MAX_VALUE
    private var sliceNodes = -1L
    private var point: SourcePoint? = null
    private var attempts = 0

    val outOfDecisions: Boolean get() = live.decisions >= params.maxDecisions

    val work: Long get() = saturatedAdd(live.nodeWork - workBefore, completion.work)

    val stats: SolveStats get() = (live.counts - countsBefore).solveStats

    fun beginSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long) {
        cut = shareEnd?.takeUnless { it() } ?: ExecutionControl.Never
        began = TimeSource.Monotonic.markNow()
        this.sliceMillis = sliceMillis
        this.sliceNodes = sliceNodes
        decisions.beginSlice(global, sliceMillis, sliceNodes)
    }

    fun advance(): SmtLiveState = live.advance(limited, cut, pause)

    // A completion cannot pause, so each attempt on one point may take one more slice than the last until one runs to
    // its end. The time counts from the start of the slice that asks, which the search may have used up already.
    fun complete(point: SourcePoint): SourceCompletion {
        if (this.point !== point) {
            this.point = point
            attempts = 0
        }
        attempts++
        var slice = stop
        if (sliceNodes >= 0L) {
            val allowance = saturatedMul(sliceNodes.coerceAtLeast(1L), attempts.toLong())
            val end = saturatedAdd(completion.work, allowance)
            slice = slice or ExecutionControl { completion.work >= end }
        }
        if (sliceMillis != Long.MAX_VALUE) {
            slice = slice or ExecutionControl.until(began + sliceMillis.milliseconds * attempts)
        }
        return completion.complete(point, slice)
    }

    override fun close() {
        try {
            live.close()
        } finally {
            completion.close()
        }
    }
}

private val SmtCheckCounts.solveStats: SolveStats
    get() = SolveStats(
        search = SearchStats(
            nodes = SumResult(decisions.toDouble()),
            fails = SumResult(conflicts.toDouble()),
            restarts = SumResult(restarts.toDouble()),
            learnedClauses = SumResult(learned.toDouble()),
        ),
    )
