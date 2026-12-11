package com.eignex.klause.lp.engine

import java.lang.management.ManagementFactory
import jdk.jfr.Event
import jdk.jfr.Name
import jdk.jfr.StackTrace

@Name("eignex.ExactLpStage")
@StackTrace(false)
internal class ExactLpStageEvent : Event() {
    @JvmField var stage: String = ""
    @JvmField var depth: Int = 0
    @JvmField var detail: String = ""
    @JvmField var threadCpuNanos: Long = -1L
}

private val exactLpThreadTimes = ManagementFactory.getThreadMXBean()

internal actual fun beginExactLpStage(stage: String, depth: Int, detail: String): (() -> Unit)? {
    if (depth < 0) return null
    val event = ExactLpStageEvent()
    if (!event.isEnabled) return null
    event.stage = stage
    event.depth = depth
    event.detail = detail
    val threadId = Thread.currentThread().threadId()
    val cpuStart = exactLpThreadTimes.currentThreadCpuTime
    event.begin()
    return {
        event.end()
        if (cpuStart >= 0L && Thread.currentThread().threadId() == threadId) {
            val cpuEnd = exactLpThreadTimes.currentThreadCpuTime
            if (cpuEnd >= cpuStart) event.threadCpuNanos = cpuEnd - cpuStart
        }
        event.commit()
    }
}
