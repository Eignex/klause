package com.eignex.klause.cli

import com.eignex.klause.util.ExecutionControl
import com.sun.management.OperatingSystemMXBean
import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory
import java.util.concurrent.locks.LockSupport

internal actual fun withBenchmarkProcessCpuLimit(limitMs: Long, solve: (ExecutionControl) -> Unit) {
    require(limitMs in 1L..Long.MAX_VALUE / NANOS_PER_MS)
    val cpu = ManagementFactory.getOperatingSystemMXBean() as? OperatingSystemMXBean
        ?: error("JVM process CPU measurement is unavailable")
    val allocation = (ManagementFactory.getThreadMXBean() as? ThreadMXBean)
        ?.takeIf { it.isThreadAllocatedMemoryEnabled }
    val allocatedBefore = allocation?.totalThreadAllocatedBytes ?: -1L
    val limit = ProcessCpuLimit(cpu, limitMs * NANOS_PER_MS)
    limit.use {
        solve(ExecutionControl { it.limitReached })
        val allocatedAfter = allocation?.totalThreadAllocatedBytes ?: -1L
        if (allocatedBefore >= 0L && allocatedAfter >= allocatedBefore) {
            println("c benchProcessAllocatedBytes=${allocatedAfter - allocatedBefore}")
        }
        println("c benchProcessCpuLimitNs=${limitMs * NANOS_PER_MS}")
        println("c benchProcessCpuReached=${it.limitReached}")
        it.reachedAtNs?.let { reached -> println("c benchProcessCpuStoppedNs=$reached") }
        println("c benchProcessCpuFinishedNs=${cpu.processCpuTime}")
    }
}

private const val NANOS_PER_MS = 1_000_000L

private class ProcessCpuLimit(private val cpu: OperatingSystemMXBean, private val targetNs: Long) : AutoCloseable {
    init {
        check(cpu.processCpuTime >= 0L) { "JVM process CPU measurement is unavailable" }
    }

    @Volatile
    private var active = true

    @Volatile
    var reachedAtNs: Long? = null
        private set
    val limitReached: Boolean get() = reachedAtNs != null

    private val sampler = Thread.ofPlatform().daemon(true).name("klause-bench-cpu").start(::watch)

    private fun watch() {
        while (active) {
            val spent = cpu.processCpuTime
            if (spent >= targetNs) {
                reachedAtNs = spent
                return
            }
            LockSupport.parkNanos(2L * NANOS_PER_MS)
        }
    }

    override fun close() {
        active = false
        LockSupport.unpark(sampler)
        sampler.join()
    }
}
