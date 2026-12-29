package com.eignex.klause.solver.search

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.klause.util.followStopControl
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Where one slice of a paused search ends: at a decision, once its share of [work] or its time is spent and at least
// one decision was taken. A propagation or theory check is never cut, and every slice moves the search.
internal class DecisionSlice(private val work: () -> Long) {
    private var global: ExecutionControl = ExecutionControl.Never
    private var endWork = Long.MAX_VALUE
    private var end: ComparableTimeMark? = null
    private var decided = false

    // The global token of the slice that is running, which stops the search for good.
    val stop: ExecutionControl = followStopControl { global }

    // A negative [sliceWork] bounds the slice by time alone.
    fun begin(global: ExecutionControl, sliceMillis: Long, sliceWork: Long) {
        this.global = global.bindStopControl()
        endWork = if (sliceWork >= 0L) saturatedAdd(work(), sliceWork) else Long.MAX_VALUE
        end = if (sliceMillis == Long.MAX_VALUE) null else TimeSource.Monotonic.markNow() + sliceMillis.milliseconds
        decided = false
    }

    fun pausesBeforeDecision(): Boolean {
        if (decided && !global() && (work() >= endWork || end?.hasPassedNow() == true)) return true
        decided = true
        return false
    }
}
