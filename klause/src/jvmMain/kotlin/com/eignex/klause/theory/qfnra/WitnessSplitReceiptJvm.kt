package com.eignex.klause.theory.qfnra

import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory

private val witnessThreads = (ManagementFactory.getThreadMXBean() as ThreadMXBean).apply {
    check(isThreadAllocatedMemorySupported)
    isThreadAllocatedMemoryEnabled = true
}
private val witnessCounters = ThreadLocal.withInitial { LongArray(16) }

internal actual fun witnessSplitCounter(): LongArray = witnessCounters.get()
internal actual fun witnessSplitAllocatedBytes(): Long = witnessThreads.currentThreadAllocatedBytes
internal actual fun witnessSplitEmit(line: String) = System.err.println(line)
