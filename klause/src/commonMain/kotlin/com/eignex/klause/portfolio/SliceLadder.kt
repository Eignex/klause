package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioProgress
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.ceil
import kotlin.time.Duration.Companion.milliseconds

internal class SliceLimits(
    val baseMillis: Long,
    val maxMillis: Long,
    val baseWork: Long,
    val maxWork: Long,
    val growth: Double,
    val probeMillis: Long = baseMillis,
    val probeWork: Long = baseWork,
)

internal class SliceLadder(private val roster: SchedulingRoster, settings: SchedulerSettings) {
    private val limits = settings.slices
    private val workScheduled = settings.workScheduled
    private val nanosPerWork = DoubleArray(roster.workers.size) { Double.POSITIVE_INFINITY }
    private val elapsedNanos = LongArray(roster.workers.size)
    private val lastReward = DoubleArray(roster.workers.size)
    private val bestViolation = DoubleArray(roster.workers.size) { Double.NaN }
    private val catchUp = DoubleArray(roster.workers.size)
    private var millis = limits.baseMillis
    private var work = limits.baseWork
    private var strideProgress = 0
    val resumptionWork: Long get() = grow(work, limits.maxWork)

    fun resetRewards() {
        lastReward.fill(0.0)
        catchUp.fill(0.0)
        bestViolation.fill(Double.NaN)
    }

    fun handleClosed(arm: Int) {
        catchUp[arm] = 0.0
        bestViolation[arm] = Double.NaN
    }

    fun observe(progress: PortfolioProgress, violation: Double?) {
        if (workScheduled || roster.workers[progress.arm].family != ArmFamily.LocalSearch) return
        if (progress.failed || progress.refuted || progress.nanos <= 0L) return
        val arm = progress.arm
        elapsedNanos[arm] = saturatedAdd(elapsedNanos[arm], progress.nanos)
        lastReward[arm] = progress.ordinaryReward
        if (progress.work <= 0L) return
        if (!progress.preparing) nanosPerWork[arm] = progress.nanos.toDouble() / progress.work
        if (roster[arm].hasResumableSearch && violation != null) {
            observeViolation(arm, violation, progress.preparing)
        }
    }

    private fun observeViolation(arm: Int, violation: Double, preparing: Boolean) {
        if (!violation.isFinite() || violation <= 0.0) return
        val previous = bestViolation[arm]
        if (violation >= previous) return
        bestViolation[arm] = violation
        if (!preparing && previous.isFinite()) catchUp[arm] = (previous - violation) / previous
    }

    fun timeAllowance(arm: Int, base: Boolean, continuingCore: Boolean): Long {
        val progress = catchUp[arm]
        catchUp[arm] = 0.0
        if (base && !continuingCore) return limits.baseMillis
        if (workScheduled || roster.workers[arm].family != ArmFamily.LocalSearch) return millis

        // A work-limited walk sets the time its peers can actually use on equal terms. Keep at least
        // a probe for startup and refresh the estimate even when the next turn ends on time.
        var fastest = Double.POSITIVE_INFINITY
        var fastestTime = 0L
        var leastTime = Long.MAX_VALUE
        var live = 0
        for (peer in roster.workers.indices) {
            if (roster.retired(peer) || elapsedNanos[peer] == 0L) continue
            if (nanosPerWork[peer] < fastest) {
                fastest = nanosPerWork[peer]
                fastestTime = elapsedNanos[peer]
            }
            leastTime = minOf(leastTime, elapsedNanos[peer])
            live++
        }
        if (live < 2) return millis
        val projected = minOf(fastest * work, millis.milliseconds.inWholeNanoseconds.toDouble())
        // A stalled walk gets at most the time even its least-served peer has had. A productive
        // walk earns back a fraction of the remaining turn in proportion to its last reward.
        val shared = minOf(projected, leastTime.toDouble())
        val rewarded = shared + lastReward[arm] * (projected - shared)
        // A walk closing the gap may still trail the pool record. Let it continue once, up to
        // the time the fastest walk has already received, without awarding shared credit.
        val continuation = shared + progress * (projected - shared)
        val targetNanos = maxOf(rewarded, minOf(continuation, fastestTime.toDouble()))
        val targetMillis = ceil(targetNanos / 1.milliseconds.inWholeNanoseconds).toLong()
        return minOf(millis, maxOf(limits.probeMillis, targetMillis))
    }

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

    // Advance once per parallel round (stride completed ordinary segments) so multi-lane runs grow slices at
    // the same wall-clock pace as single-lane runs instead of `lanes` times faster.
    fun advance(stride: Int = 1) {
        if (++strideProgress < stride.coerceAtLeast(1)) return
        strideProgress = 0
        millis = grow(millis, limits.maxMillis)
        work = resumptionWork
    }

    private fun grow(current: Long, cap: Long): Long = (current * limits.growth).toLong().coerceAtMost(cap)
}
