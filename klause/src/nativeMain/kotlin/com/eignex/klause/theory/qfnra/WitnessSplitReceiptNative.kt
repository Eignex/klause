package com.eignex.klause.theory.qfnra

@kotlin.concurrent.ThreadLocal
private val witnessCounters = LongArray(16)

internal actual fun witnessSplitCounter(): LongArray = witnessCounters
internal actual fun witnessSplitAllocatedBytes(): Long = -1
internal actual fun witnessSplitEmit(line: String) = Unit
