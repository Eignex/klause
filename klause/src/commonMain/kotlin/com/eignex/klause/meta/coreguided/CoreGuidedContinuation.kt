package com.eignex.klause.meta.coreguided

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.saturatedAdd

internal class CoreGuidedContinuation(
    initialMillis: Long? = null,
    private val initialWork: Long? = null,
) {
    var maximumMillis: Long? = initialMillis
        private set
    var maximumWork: Long? = initialWork
        private set
    var grants: Long = 0L
        private set
    private var fundedCores = 0L

    // Any fresh completed core that raises the lower bound qualifies for another grant while the
    // objective gap remains open (or before a finite incumbent exists). Leaves 1 / peer-share of
    // remaining caller time for peer workers.
    fun fund(
        cores: Long,
        lower: BigInt,
        rise: BigInt,
        incumbent: Double?,
        spentMillis: Long,
        remainingMillis: Long?,
    ): Boolean {
        val currentLimit = maximumMillis ?: return false
        if (cores <= fundedCores || rise <= BIG_ZERO || remainingMillis == null || remainingMillis <= 0L ||
            incumbent?.isNaN() == true
        ) {
            return false
        }
        if (gapClosed(lower, incumbent)) return false
        val grant = maxOf(1L, remainingMillis - remainingMillis / CORE_CONTINUATION_PEER_SHARE_DENOMINATOR)
        val limit = saturatedAdd(spentMillis, grant)
        if (limit <= currentLimit) return false
        maximumMillis = limit
        fundedCores = cores
        grants = saturatedAdd(grants, 1L)
        return true
    }

    // Extends the work-scheduled trial allowance by its initial step whenever a fresh core raises the lower bound.
    fun fundWork(
        cores: Long,
        lower: BigInt,
        rise: BigInt,
        incumbent: Double?,
        spentWork: Long,
    ): Boolean {
        val currentLimit = maximumWork ?: return false
        val step = initialWork ?: return false
        if (cores <= fundedCores || rise <= BIG_ZERO || step <= 0L || incumbent?.isNaN() == true) return false
        if (gapClosed(lower, incumbent)) return false
        val limit = saturatedAdd(spentWork, step)
        if (limit <= currentLimit) return false
        maximumWork = limit
        fundedCores = cores
        grants = saturatedAdd(grants, 1L)
        return true
    }

    private fun gapClosed(lower: BigInt, incumbent: Double?): Boolean {
        if (incumbent == null || !incumbent.isFinite()) return false
        val upper = BigFraction.ofDouble(incumbent) ?: return true
        return upper <= BigFraction.of(lower, BIG_ONE)
    }
}
