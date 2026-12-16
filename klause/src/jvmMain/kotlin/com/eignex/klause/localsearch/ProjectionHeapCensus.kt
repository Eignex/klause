package com.eignex.klause.localsearch

import java.lang.management.ManagementFactory

internal actual fun projectionHeapCensus(stage: String) {
    val heap = ManagementFactory.getMemoryMXBean().heapMemoryUsage
    val collections = ManagementFactory.getGarbageCollectorMXBeans().joinToString(",") {
        "${it.name}=${it.collectionCount}/${it.collectionTime}"
    }
    val elapsed = ManagementFactory.getRuntimeMXBean().uptime
    println("% 5378 t=$elapsed thread=${Thread.currentThread().name} $stage used=${heap.used} committed=${heap.committed} max=${heap.max} gc=$collections")
}
