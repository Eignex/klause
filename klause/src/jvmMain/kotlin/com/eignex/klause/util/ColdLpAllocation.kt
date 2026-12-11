package com.eignex.klause.util

import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory

private val sampledOwner = ThreadLocal<Boolean>()
private val allocationBean = ManagementFactory.getThreadMXBean() as? ThreadMXBean

internal actual fun firstLpOwnerAllocationCounter(): (() -> Long)? {
    if (sampledOwner.get() == true) return null
    val bean = allocationBean ?: return null
    if (!bean.isThreadAllocatedMemoryEnabled) return null
    sampledOwner.set(true)
    val thread = Thread.currentThread()
    return { if (Thread.currentThread() === thread) bean.currentThreadAllocatedBytes else -1L }
}
