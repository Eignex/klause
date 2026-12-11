package com.eignex.klause.util

import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory

private val allocationBean = ManagementFactory.getThreadMXBean() as? ThreadMXBean

internal actual fun basisAcquisitionBytes(): Long = allocationBean?.takeIf {
    it.isThreadAllocatedMemoryEnabled
}?.currentThreadAllocatedBytes ?: -1L
