package com.eignex.klause.portfolio

import java.lang.management.ManagementFactory
import javax.management.ObjectName

private val captureEnabled = java.lang.Boolean.getBoolean("klause.sheep.heap")
private val censusPhases = mutableSetOf(
    "portfolio-ready", "cp-indexes-ready", "cp-metadata-start", "watch-before", "watch-early",
    "ls-factors-built-prefix", "ls-projection-ready", "core-root-units-prefix",
)
private var markerCount = 0

@Synchronized
internal actual fun sheepHeapCheckpoint(phase: String, detail: String) {
    if (!captureEnabled || (markerCount++ >= 50 && phase !in censusPhases && !phase.startsWith("core-root"))) return
    val runtime = Runtime.getRuntime()
    val used = runtime.totalMemory() - runtime.freeMemory()
    System.err.println("SHEEP_HEAP $phase $detail uptimeMs=${ManagementFactory.getRuntimeMXBean().uptime} used=$used")
    if (!censusPhases.remove(phase)) return
    val histogram = ManagementFactory.getPlatformMBeanServer().invoke(
        ObjectName("com.sun.management:type=DiagnosticCommand"),
        "gcClassHistogram",
        arrayOf<Any>(emptyArray<String>()),
        arrayOf("[Ljava.lang.String;"),
    ) as String
    for (line in histogram.lineSequence().withIndex()) {
        if (line.index < 34 || line.value.startsWith("Total")) {
            System.err.println("SHEEP_HIST $phase ${line.value}")
        }
    }
}
