package com.eignex.klause.lp.engine

import java.lang.management.ManagementFactory
import jdk.jfr.Event
import jdk.jfr.Label
import jdk.jfr.Name
import jdk.jfr.StackTrace
import jdk.jfr.Threshold
import jdk.jfr.Timespan

@Name("klause.LpExactTimeline")
@Label("LP exact timeline")
@StackTrace(false)
@Threshold("0 ns")
private class LpExactTimelineEvent(
    val phase: String,
    val rows: Int,
    val columns: Int,
) : Event(), LpExactTimelineSpan {
    @Timespan(Timespan.NANOSECONDS)
    var threadCpu: Long = -1L

    @Transient
    var startedOnCpu: Long = -1L

    override fun finish() {
        end()
        val finishedOnCpu = if (startedOnCpu >= 0L) cpuClock?.currentThreadCpuTime ?: -1L else -1L
        if (finishedOnCpu >= startedOnCpu && startedOnCpu >= 0L) threadCpu = finishedOnCpu - startedOnCpu
        commit()
    }
}

private val cpuClock by lazy {
    val setup = LpExactTimelineEvent("observer-setup", 0, 0)
    setup.begin()
    try {
        ManagementFactory.getThreadMXBean().takeIf { it.isCurrentThreadCpuTimeSupported && it.isThreadCpuTimeEnabled }
    } finally {
        setup.end()
        setup.commit()
    }
}

internal actual fun beginLpExactTimeline(phase: String, rows: Int, columns: Int): LpExactTimelineSpan? {
    val event = LpExactTimelineEvent(phase, rows, columns)
    if (!event.isEnabled) return null
    event.startedOnCpu = cpuClock?.currentThreadCpuTime ?: -1L
    event.begin()
    return event
}
