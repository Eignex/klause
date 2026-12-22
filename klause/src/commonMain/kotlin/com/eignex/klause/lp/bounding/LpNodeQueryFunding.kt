package com.eignex.klause.lp.bounding

internal class LpNodeQueryFunding(private val opsPerNode: Long, warmup: Int) {
    private val capacity = if (opsPerNode <= 0L) 0L else {
        val count = warmup.coerceAtLeast(1).toLong()
        if (opsPerNode > Long.MAX_VALUE / count) Long.MAX_VALUE else opsPerNode * count
    }
    private var credit = capacity
    private var delay = 0
    private var remaining = 0

    // The first observation establishes the baseline after setup. Later deltas include
    // intervening guidance and maintenance; an overshoot remains debt until node credit repays it.
    private var observedWork = -1L

    val available: Boolean get() = opsPerNode <= 0L || credit > 0L

    fun spendsWarmupBudget(work: Long): Boolean = capacity > 0L && work >= capacity

    fun observeWork(
        totalWork: Long, funding: LpNodeQueryFunding = this, recordOrdinaryDebt: Boolean = false,
    ) {
        if (opsPerNode <= 0L) return
        val previous = observedWork
        observedWork = totalWork
        if (previous >= 0L) {
            val work = if (totalWork == Long.MAX_VALUE) Long.MAX_VALUE else totalWork - previous
            funding.recordWork(work)
            if (recordOrdinaryDebt) recordWork(work)
        }
    }

    fun observeNode() {
        if (opsPerNode <= 0L) return
        credit = if (credit < 0L) credit + opsPerNode else {
            credit + minOf(opsPerNode, capacity - credit)
        }
    }

    fun recordWork(work: Long) {
        if (opsPerNode <= 0L || work <= 0L) return
        credit = if (credit < Long.MIN_VALUE + work) Long.MIN_VALUE else credit - work
    }

    // Count funded opportunities only. The first costly miss gets an immediate retry, then
    // double the delay up to one warmup window of opportunities per warmup node.
    fun admitPreparation(): Boolean {
        if (remaining == 0) return true
        remaining--
        return false
    }

    // Small assemblies are cheap enough to keep the ordinary cadence. Compare by division
    // because a configured per-node allowance can be close to Long.MAX_VALUE.
    fun recordPreparation(missed: Boolean, work: Long) {
        if (!missed || opsPerNode <= 0L || work / opsPerNode < MIN_PREPARATION_NODES) {
            delay = 0
            remaining = 0
            return
        }
        remaining = delay
        delay = if (delay == 0) LpEffortLadder.DEFAULT_WARMUP else minOf(delay * 2, MAX_DELAY)
    }

    private companion object {
        const val MIN_PREPARATION_NODES = LpEffortLadder.DEFAULT_WARMUP / 4
        const val MAX_DELAY = LpEffortLadder.DEFAULT_WARMUP * LpEffortLadder.DEFAULT_WARMUP
    }
}
