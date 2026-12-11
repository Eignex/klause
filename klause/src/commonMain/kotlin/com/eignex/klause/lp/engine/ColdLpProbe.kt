package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos

internal enum class ColdLpBucket {
    CONTROL, SCALING, SCRATCH, COLUMNS, BASIS_PHASES, ROW_VIEW,
    OTHER, CHECKPOINT, RHS, LEAVING, ROW_PRODUCTS, ENTERING, FTRAN, BTRAN, UPDATE, REFACTOR,
}

internal class ColdLpProbe(private val allocatedBytes: () -> Long) {
    private val nanos = LongArray(ColdLpBucket.entries.size)
    private val bytes = LongArray(nanos.size)
    private var bucket = ColdLpBucket.CONTROL
    private var lastBytes = allocatedBytes()
    private var lastTime = monotonicNanos()
    private var validBytes = lastBytes >= 0L
    private var blockStarted = false
    private var measuringBlock = false
    private var firstPivot = 0
    private var finalPivot = 0

    fun transition(next: ColdLpBucket): ColdLpBucket {
        val now = monotonicNanos()
        val allocated = allocatedBytes()
        nanos[bucket.ordinal] += now - lastTime
        if (allocated < lastBytes || allocated < 0L) validBytes = false
        if (validBytes) bytes[bucket.ordinal] += allocated - lastBytes
        lastTime = now
        lastBytes = allocated
        val previous = bucket
        bucket = next
        return previous
    }

    fun finishOwner(rows: Int, columns: Int, reusedLayout: Boolean) {
        transition(ColdLpBucket.OTHER)
        report("owner rows=$rows columns=$columns reusedLayout=$reusedLayout")
    }

    fun beginBlock(pivots: Int): Boolean {
        if (blockStarted) return false
        blockStarted = true
        nanos.fill(0L)
        bytes.fill(0L)
        lastBytes = allocatedBytes()
        lastTime = monotonicNanos()
        validBytes = lastBytes >= 0L
        measuringBlock = true
        firstPivot = pivots
        return true
    }

    fun pivotCompleted(pivots: Int) {
        if (measuringBlock && pivots - firstPivot == 50) stopBlock(pivots)
    }

    fun finishBlock(pivots: Int) {
        if (measuringBlock) stopBlock(pivots)
        report("dual pivots=${finalPivot - firstPivot}")
    }

    private fun stopBlock(pivots: Int) {
        transition(ColdLpBucket.OTHER)
        finalPivot = pivots
        measuringBlock = false
    }

    inline fun <T> measure(stage: ColdLpBucket, block: () -> T): T {
        if (!measuringBlock) return block()
        val previous = transition(stage)
        try {
            return block()
        } finally {
            transition(previous)
        }
    }

    private fun report(label: String) {
        val stages = ColdLpBucket.entries.filter { nanos[it.ordinal] > 0L }.joinToString(",") {
            "${it.name}:${nanos[it.ordinal]}:${bytes[it.ordinal]}"
        }
        println("COLD_LP $label validBytes=$validBytes stages=$stages")
    }
}
