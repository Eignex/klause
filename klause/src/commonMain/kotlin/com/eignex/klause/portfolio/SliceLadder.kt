package com.eignex.klause.portfolio

import com.eignex.util.numbers.saturatedAdd

internal class SliceLimits(
    val baseMillis: Long,
    val maxMillis: Long,
    val baseWork: Long,
    val maxWork: Long,
    val growth: Double,
)

internal class SliceLadder(private val limits: SliceLimits) {
    private var millis = limits.baseMillis
    private var work = limits.baseWork
    val resumptionWork: Long get() = grow(work, limits.maxWork)

    fun timeAllowance(base: Boolean, continuingCore: Boolean): Long =
        if (base && !continuingCore) limits.baseMillis else millis

    fun workAllowance(base: Boolean, continuingCore: Boolean, funded: Boolean): Long = when {
        continuingCore -> {
            val twiceBase = saturatedAdd(limits.baseWork, limits.baseWork)
            val continuationWork = minOf(limits.maxWork, saturatedAdd(twiceBase, twiceBase))
            maxOf(work, continuationWork)
        }
        base -> limits.baseWork
        funded -> resumptionWork
        else -> work
    }

    fun advance() {
        millis = grow(millis, limits.maxMillis)
        work = resumptionWork
    }

    private fun grow(current: Long, cap: Long): Long = (current * limits.growth).toLong().coerceAtMost(cap)
}
