package com.eignex.klause.portfolio

import java.lang.management.ManagementFactory
import javax.management.ObjectName

private val enabled = java.lang.Boolean.getBoolean("klause.sheep.startup.census")
private val counts = HashMap<String, Int>()
private val histogramPhases = setOf("propagator-directory", "scoring-occurrences", "prop-private-queue", "ls-buffers")

@Synchronized
internal actual fun startupCheckpoint(phase: String, detail: String) {
    if (!enabled) return
    val count = counts[phase] ?: 0
    if (count >= 18) return
    counts[phase] = count + 1
    val runtime = Runtime.getRuntime()
    val used = runtime.totalMemory() - runtime.freeMemory()
    val uptime = ManagementFactory.getRuntimeMXBean().uptime
    System.err.println("STARTUP_CENSUS $phase sample=$count used=$used uptimeMs=$uptime $detail")
    if (count != 0 || phase !in histogramPhases) return
    val histogram = ManagementFactory.getPlatformMBeanServer().invoke(
        ObjectName("com.sun.management:type=DiagnosticCommand"),
        "gcClassHistogram",
        arrayOf<Any>(emptyArray<String>()),
        arrayOf("[Ljava.lang.String;"),
    ) as String
    for ((lineNumber, line) in histogram.lineSequence().withIndex()) {
        if (lineNumber < 60 || line.startsWith("Total") ||
            line.contains("ReifiedPseudoBoolean") || line.contains("Propagator;") ||
            line.contains("Invariant;") || line.contains("klause.propagation.Assumptions")) {
            System.err.println("STARTUP_HIST $phase $line")
        }
    }
}
