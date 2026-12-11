package com.eignex.klause.util

import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory

private val allocationBean = ManagementFactory.getThreadMXBean() as? ThreadMXBean

internal actual fun currentWitnessAllocationCounter(): (() -> Long)? {
    val bean = allocationBean ?: return null
    if (!bean.isThreadAllocatedMemoryEnabled) return null
    val owner = Thread.currentThread()
    return { if (Thread.currentThread() === owner) bean.currentThreadAllocatedBytes else -1L }
}
