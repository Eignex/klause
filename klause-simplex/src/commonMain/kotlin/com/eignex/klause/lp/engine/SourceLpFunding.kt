package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class SourceLpFunding(
    private val workLimit: Long,
    private val allocationLimit: Long,
) {
    init {
        require(workLimit >= 0 && allocationLimit >= 0)
    }

    var spent: Long = 0
        private set
    var allocated: Long = 0
        private set
    private var granted = 0L
    private var scopedLimit = Long.MAX_VALUE
    val remainingWork: Long get() = (minOf(workLimit, scopedLimit) - spent).coerceAtLeast(0L)
    val totalRemainingWork: Long get() = (workLimit - spent).coerceAtLeast(0L)
    val remainingAllocation: Long get() = (allocationLimit - allocated).coerceAtLeast(0L)
    val availableWork: Long get() = (minOf(workLimit, granted, scopedLimit) - spent).coerceAtLeast(0L)
    val canOfferMoreWork: Boolean get() = availableWork < (workLimit - spent).coerceAtLeast(0L)
    val exhausted: Boolean get() = spent >= workLimit || allocated >= allocationLimit
    val paused: Boolean get() = exhausted || availableWork == 0L

    fun grant(work: Long) {
        require(work >= 0)
        granted = spent + minOf(work, (workLimit - spent).coerceAtLeast(0))
    }

    fun <T> withinWorkAllowance(work: Long, block: () -> T): T {
        require(work >= 0L)
        val enclosingLimit = scopedLimit
        scopedLimit = spent + minOf(work, availableWork)
        return try {
            block()
        } finally {
            scopedLimit = enclosingLimit
        }
    }

    fun charge(work: Long, allocation: Long = 0) {
        require(work >= 0 && allocation >= 0)
        spent += minOf(work, Long.MAX_VALUE - spent)
        allocated += minOf(allocation, Long.MAX_VALUE - allocated)
    }

    fun reserveAllocation(bytes: Long): Boolean {
        require(bytes >= 0L)
        if (bytes > remainingAllocation) return false
        charge(0L, bytes)
        return true
    }
}
