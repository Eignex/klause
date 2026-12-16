package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.VarRemap
import java.lang.management.ManagementFactory
import java.lang.ref.WeakReference
import java.util.concurrent.atomic.AtomicBoolean

private class Sample(
    val boolCount: Int,
    val retained: WeakReference<VarRemap>,
    val planned: WeakReference<VarRemap>,
    val composed: WeakReference<VarRemap>,
)

private val sampleOnce = AtomicBoolean()
private val remapSample = ThreadLocal<Sample>()

internal actual fun noteHintRemapLifetime(factors: Int, retained: VarRemap, planned: VarRemap, composed: VarRemap) {
    if (factors < 1_000_000 || !java.lang.Boolean.getBoolean("klause.hintRemapLifetime") ||
        !sampleOnce.compareAndSet(false, true)
    ) return
    remapSample.set(Sample(composed.boolCount, WeakReference(retained), WeakReference(planned), WeakReference(composed)))
}

internal actual fun collectHintRemapLifetime() {
    val sample = remapSample.get() ?: return
    remapSample.remove()
    val memory = ManagementFactory.getMemoryMXBean()
    val occupied = memory.heapMemoryUsage.used
    System.gc()
    val heap = memory.heapMemoryUsage
    val retained = sample.retained.get() != null
    val planned = sample.planned.get() != null
    val composed = sample.composed.get() != null
    System.err.println(
        "HINTREMAP bools=${sample.boolCount} retained=$retained planned=$planned composed=$composed " +
            "occupied=$occupied live=${heap.used} max=${heap.max} headroom=${heap.max - heap.used}",
    )
}
