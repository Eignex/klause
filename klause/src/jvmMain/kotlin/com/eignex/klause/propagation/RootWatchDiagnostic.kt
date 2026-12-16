package com.eignex.klause.propagation

import java.lang.management.ManagementFactory
import java.util.concurrent.atomic.AtomicBoolean
import javax.management.ObjectName

private val rootWatchSampled = AtomicBoolean()

internal actual fun startRootWatchDiagnostic(shared: Boolean, factors: Int, literals: Int): Boolean {
    if (!java.lang.Boolean.getBoolean("klause.rootWatchDiagnostic") || shared || factors < 1_000_000 ||
        !rootWatchSampled.compareAndSet(false, true)
    ) return false
    rootWatchDiagnostic("entry factors=$factors literals=$literals")
    return true
}

internal actual fun rootWatchDiagnostic(stage: String, histogram: Boolean) {
    val beans = ManagementFactory.getPlatformMBeanServer().takeIf { histogram }
    val counts = beans?.invoke(
        ObjectName("com.sun.management:type=DiagnosticCommand"), "gcClassHistogram",
        arrayOf(emptyArray<String>()), arrayOf("[Ljava.lang.String;"),
    ) as? String
    if (!histogram) System.gc()
    val heap = ManagementFactory.getMemoryMXBean().heapMemoryUsage
    System.err.println("ROOTWATCH $stage live=${heap.used} committed=${heap.committed} " +
        "max=${heap.max} headroom=${heap.max - heap.used}")
    counts?.lineSequence()?.take(28)?.forEach { System.err.println("ROOTWATCH histogram $it") }
}
