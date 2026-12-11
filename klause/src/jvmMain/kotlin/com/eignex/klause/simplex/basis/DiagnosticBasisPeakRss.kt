package com.eignex.klause.simplex.basis

import java.io.File
import java.io.IOException

internal actual fun diagnosticBasisPeakRssKiB(): Long = try {
    File("/proc/self/status").useLines { status ->
        status.firstOrNull { it.startsWith("VmHWM:") }?.substringAfter(':')
            ?.trim()?.substringBefore(' ')?.toLongOrNull() ?: -1L
    }
} catch (_: IOException) {
    -1L
}
