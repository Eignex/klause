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
    private var millis = limits.baseMillis
    private var work = limits.baseWork
    private var strideProgress = 0
    val resumptionWork: Long get() = grow(work, limits.maxWork)

    fun observe(progress: PortfolioProgress) {
        if (workScheduled || roster.workers[progress.arm].family != ArmFamily.LocalSearch) return
        if (progress.failed || progress.refuted || progress.nanos <= 0L) return
        val arm = progress.arm
        elapsedNanos[arm] = saturatedAdd(elapsedNanos[arm], progress.nanos)
        if (!progress.preparing && progress.work > 0L) nanosPerWork[arm] = progress.nanos.toDouble() / progress.work
    }

    fun timeAllowance(arm: Int, base: Boolean, continuingCore: Boolean): Long {
        if (base && !continuingCore) return limits.baseMillis
        if (workScheduled || roster.workers[arm].family != ArmFamily.LocalSearch) return millis

        // A work-limited walk sets the time its peers can actually use on equal terms. Keep at least
        // a probe for startup and refresh the estimate even when the next turn ends on time.
        var fastest = Double.POSITIVE_INFINITY
        var leastTime = Long.MAX_VALUE
        var live = 0
        for (peer in roster.workers.indices) {
            if (roster.retired(peer) || elapsedNanos[peer] == 0L) continue
            fastest = minOf(fastest, nanosPerWork[peer])
            leastTime = minOf(leastTime, elapsedNanos[peer])
            live++
        }
        if (live < 2) return millis
        // A short early turn can be followed by a much larger work grant. Keep a single turn
        // within the time even the least-served walk has had across all its turns.
        val targetNanos = minOf(fastest * work, leastTime.toDouble())
        val projected = ceil(targetNanos / 1.milliseconds.inWholeNanoseconds).toLong()
        return minOf(millis, maxOf(limits.probeMillis, projected))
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
