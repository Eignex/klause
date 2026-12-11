package com.eignex.klause.util

import kotlin.time.TimeSource

internal expect fun basisAcquisitionBytes(): Long

internal inline fun <T> observeBasisAcquisition(rows: Int, columns: Int, entries: Int, block: () -> T): T {
    val startBytes = basisAcquisitionBytes()
    if (startBytes < 0L) return block()
    val started = TimeSource.Monotonic.markNow()
    val result = block()
    val elapsed = started.elapsedNow().inWholeNanoseconds
    val allocated = basisAcquisitionBytes() - startBytes
    println("LP_BASIS_ACQUISITION rows=$rows columns=$columns entries=$entries bytes=$allocated nanos=$elapsed")
    return result
}
