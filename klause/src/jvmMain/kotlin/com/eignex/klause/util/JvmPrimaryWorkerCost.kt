package com.eignex.klause.util

import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory

private val workerClock = ThreadLocal<PrimaryWorkerClock>()

private val allocationBean by lazy { ManagementFactory.getThreadMXBean() as? ThreadMXBean }

internal actual fun primaryWorkerAllocationCounter(): (() -> Long)? {
    val bean = allocationBean ?: return null
    if (!bean.isThreadAllocatedMemoryEnabled) return null
    val thread = Thread.currentThread()
    return { if (Thread.currentThread() === thread) bean.currentThreadAllocatedBytes else -1L }
}

internal actual var activePrimaryWorkerClock: PrimaryWorkerClock?
    get() = workerClock.get()
    set(value) {
        if (value == null) workerClock.remove() else workerClock.set(value)
    }
