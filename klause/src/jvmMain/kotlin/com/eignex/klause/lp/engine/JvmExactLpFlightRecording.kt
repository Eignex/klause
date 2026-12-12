package com.eignex.klause.lp.engine

import com.sun.management.ThreadMXBean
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
    @JvmField var allocatedBytes: Long = -1L
}

private val exactLpThreadTimes = ManagementFactory.getThreadMXBean()
private val exactLpAllocation by lazy {
    (exactLpThreadTimes as? ThreadMXBean)?.takeIf { it.isThreadAllocatedMemorySupported }?.also {
        if (!it.isThreadAllocatedMemoryEnabled) it.isThreadAllocatedMemoryEnabled = true
    }
}

internal actual fun beginExactLpStage(stage: String, depth: Int, detail: String): (() -> Unit)? {
    if (depth < 0) return null
    val event = ExactLpStageEvent()
    if (!event.isEnabled) return null
    event.stage = stage
    event.depth = depth
    event.detail = detail
    val threadId = Thread.currentThread().threadId()
    val allocation = if (depth == 0 && (stage == "owner-preparation" || stage == "float-query")) {
        exactLpAllocation
    } else null
    val cpuStart = exactLpThreadTimes.currentThreadCpuTime
    val allocationStart = allocation?.getThreadAllocatedBytes(threadId) ?: -1L
    event.begin()
    return {
        event.end()
        if (Thread.currentThread().threadId() == threadId) {
            if (cpuStart >= 0L) {
                val cpuEnd = exactLpThreadTimes.currentThreadCpuTime
                if (cpuEnd >= cpuStart) event.threadCpuNanos = cpuEnd - cpuStart
            }
            if (allocationStart >= 0L && allocation != null) {
                val allocationEnd = allocation.getThreadAllocatedBytes(threadId)
                if (allocationEnd >= allocationStart) event.allocatedBytes = allocationEnd - allocationStart
            }
        }
        event.commit()
    }
}
