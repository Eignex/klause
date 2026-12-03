package com.eignex.klause.solver.pipeline

import java.io.File
import java.io.IOException

internal actual fun recordCompleteWorkerRss(stage: String) {
    val now = System.nanoTime()
    val runtime = Runtime.getRuntime()
    val committed = runtime.totalMemory()
    val used = committed - runtime.freeMemory()
    val (resident, highWater) = try {
        File("/proc/self/status").bufferedReader().use { status ->
            var current = -1L
            var peak = -1L
            for (line in status.lineSequence()) {
                when {
                    line.startsWith("VmRSS:") -> current = line.substringAfter(':').trim().substringBefore(' ').toLong()
                    line.startsWith("VmHWM:") -> peak = line.substringAfter(':').trim().substringBefore(' ').toLong()
                }
                if (current >= 0L && peak >= 0L) break
            }
            current to peak
        }
    } catch (_: IOException) {
        -1L to -1L
    }
    System.err.println("WORKER_RSS stage=$stage ns=$now rssKiB=$resident hwmKiB=$highWater" +
        " heapUsedBytes=$used heapCommittedBytes=$committed")
}
