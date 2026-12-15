package com.eignex.klause.theory

import java.lang.management.ManagementFactory
import jdk.jfr.Event
import jdk.jfr.Name
import jdk.jfr.StackTrace

@Name("eignex.ExactOpeningStage")
@StackTrace(false)
internal class ExactOpeningStageEvent : Event() {
    @JvmField var stage: String = ""
    @JvmField var threadCpuNanos: Long = -1L
}

private val threadTimes = ManagementFactory.getThreadMXBean()

internal actual fun beginExactOpeningStage(stage: String): (() -> Unit)? {
    val event = ExactOpeningStageEvent()
    if (!event.isEnabled) return null
    event.stage = stage
    val cpuStart = threadTimes.currentThreadCpuTime
    event.begin()
    return {
        event.end()
        if (cpuStart >= 0L) {
            val cpuEnd = threadTimes.currentThreadCpuTime
            if (cpuEnd >= cpuStart) event.threadCpuNanos = cpuEnd - cpuStart
        }
        event.commit()
    }
}
