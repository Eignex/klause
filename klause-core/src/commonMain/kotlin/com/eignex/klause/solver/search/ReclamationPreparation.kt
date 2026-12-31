package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// The work and scratch memory one window of learned-row cleanup may spend. A step that does not fit throws [Deferred]
// before it starts, and the owner keeps its cursor for the next window.
@InternalKlauseApi
class ReclamationPreparation(
    private val maxWork: Long,
    private val maxScratchBytes: Long,
    private val cancelled: () -> Boolean,
    private val charge: (Long) -> Unit,
) {
    var work = 0L
        private set
    var atomicUnits = 0L
        private set
    private var scratch = 0L
    var progressed = false
        private set

    fun advanced() {
        progressed = true
    }
    val remainingWork: Long get() = maxWork - work

    fun supports(units: Long, scratchBytes: Long): Boolean = units <= maxWork && scratchBytes <= maxScratchBytes

    fun visit(units: Long = 1L, scratchBytes: Long = 0L) {
        if (!tryVisit(units, scratchBytes)) throw Deferred
    }

    // Polls again after the charge, so the step it pays for never starts on a cancelled budget.
    fun fund(units: Long = 1L, scratchBytes: Long = 0L) {
        visit(units, scratchBytes)
        visit(0L)
    }

    fun tryVisit(units: Long, scratchBytes: Long = 0L): Boolean {
        if (cancelled() || units > maxWork - work || scratchBytes > maxScratchBytes - scratch) return false
        charge(units)
        work += units
        scratch += scratchBytes
        return true
    }

    fun atomic(units: Long, scratchBytes: Long = 0L) {
        visit()
        if (units > (maxWork - work - atomicUnits) / RECLAMATION_ATOMIC_PRICE ||
            scratchBytes > maxScratchBytes - scratch) throw Deferred
        atomicUnits += units * RECLAMATION_ATOMIC_PRICE
        scratch += scratchBytes
    }

    fun atomicCopy(column: IntArrayList) {
        val capacity = column.borrowBackingArray().size.toLong()
        atomic(capacity, capacity * Int.SIZE_BYTES)
    }

    fun ready() {
        if (cancelled() || atomicUnits > maxWork - work) throw Deferred
    }

    @InternalKlauseApi
    object Deferred : RuntimeException()
}
