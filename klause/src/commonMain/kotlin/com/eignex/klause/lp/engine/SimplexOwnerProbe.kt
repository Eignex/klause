package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal class SimplexOwnerProbe(private val work: LpWork) {
    private val nanos = LongArray(SimplexProfilePhase.entries.size)
    private val operations = LongArray(nanos.size)
    private val calls = LongArray(nanos.size)
    private val firstNanos = LongArray(nanos.size)
    private var nestedNanos = 0L
    private var nestedWork = 0L
    private var reported = false
    var backendWork = 0L
    var backendBuilds = 0L
    var backendDeclines = 0L

    inline fun <T> record(phase: SimplexProfilePhase, block: () -> T): T {
        val parentNanos = nestedNanos
        val parentWork = nestedWork
        nestedNanos = 0L
        nestedWork = 0L
        val beforeWork = work.ops
        val start = TimeSource.Monotonic.markNow()
        try {
            return block()
        } finally {
            val elapsed = start.elapsedNow().inWholeNanoseconds
            val charged = (work.ops - beforeWork).coerceAtLeast(0L)
            val index = phase.ordinal
            val exclusive = (elapsed - nestedNanos).coerceAtLeast(0L)
            if (calls[index] == 0L) firstNanos[index] = exclusive
            calls[index]++
            nanos[index] += exclusive
            operations[index] += (charged - nestedWork).coerceAtLeast(0L)
            nestedNanos = parentNanos + elapsed
            nestedWork = parentWork + charged
        }
    }

    fun report(owner: Int, rows: Int, columns: Int) {
        if (reported) return
        reported = true
        println("; phase8-build $owner $rows $columns $backendBuilds $backendDeclines $backendWork")
        for (phase in SimplexProfilePhase.entries) {
            val index = phase.ordinal
            if (calls[index] == 0L) continue
            println("; phase8-category $owner $rows $columns $phase ${calls[index]} ${nanos[index]} " +
                "${operations[index]} ${firstNanos[index]}")
        }
    }
}
