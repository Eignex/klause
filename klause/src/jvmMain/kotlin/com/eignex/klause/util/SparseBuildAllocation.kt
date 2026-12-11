package com.eignex.klause.util

import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory

private val allocationBean = ManagementFactory.getThreadMXBean() as? ThreadMXBean
private val sampledBuilds = ThreadLocal<Int>()

internal actual fun sparseBuildAllocationCounter(): (() -> Long)? {
    val count = sampledBuilds.get() ?: 0
    val bean = allocationBean ?: return null
    if (count >= 16 || !bean.isThreadAllocatedMemoryEnabled) return null
    sampledBuilds.set(count + 1)
    val thread = Thread.currentThread()
    return { if (Thread.currentThread() === thread) bean.currentThreadAllocatedBytes else -1L }
}
