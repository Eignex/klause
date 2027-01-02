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
    val explicitMaxWork: Boolean = maxWork != DEFAULT_MAX_SLICE_WORK,
)

internal class SliceLadder(
    private val roster: SchedulingRoster,
    settings: SchedulerSettings,
    private val isStandbyInactive: (Int) -> Boolean = { false },
) {
    private val limits = settings.slices
    private val workScheduled = settings.workScheduled
    private val nodeBudget = settings.nodeBudget
    private val nanosPerWork = DoubleArray(roster.workers.size) { Double.POSITIVE_INFINITY }
    private val elapsedNanos = LongArray(roster.workers.size)
    private val lastReward = DoubleArray(roster.workers.size)
    private val bestViolation = DoubleArray(roster.workers.size) { Double.NaN }
    private val catchUp = DoubleArray(roster.workers.size)
    private val completedSegments = IntArray(roster.workers.size)
    private val observedSpatialBnb = BooleanArray(roster.workers.size)
    private val lpProved = BooleanArray(roster.workers.size)
    private var followUp = -1
    private var millis = limits.baseMillis
    private var work = limits.baseWork
    private var strideProgress = 0
    val resumptionWork: Long get() = grow(work, limits.maxWork)

    fun resetRewards() {
        lastReward.fill(0.0)
        catchUp.fill(0.0)
        followUp = -1
        bestViolation.fill(Double.NaN)
    }

    fun handleClosed(arm: Int) {
        catchUp[arm] = 0.0
        bestViolation[arm] = Double.NaN
        completedSegments[arm] = 0
        lpProved[arm] = false
        if (followUp == arm) followUp = -1
    }

    fun observe(
        progress: PortfolioProgress,
        violation: Double?,
        backend: String? = null,
        lpProductive: Boolean = false,
    ) {
        if (workScheduled || progress.failed || progress.refuted) return
        val arm = progress.arm
        val worker = roster.workers[arm]
        if (worker.auxiliaryProof) return
        if (backend == "spatial-bnb" || backend == "bt/spatial-bnb") observedSpatialBnb[arm] = true
        if (lpProductive) lpProved[arm] = true
        if (progress.nanos <= 0L) return
        elapsedNanos[arm] = saturatedAdd(elapsedNanos[arm], progress.nanos)
        if (!progress.preparing && progress.work > 0L) {
            nanosPerWork[arm] = progress.nanos.toDouble() / progress.work
            if (completedSegments[arm] < Int.MAX_VALUE) completedSegments[arm]++
        }
        if (!worker.family.observable) return
        lastReward[arm] = progress.ordinaryReward
        if (worker.family != ArmFamily.LocalSearch || progress.work <= 0L) return
        if (roster[arm].hasResumableHandle && violation != null) {
            observeViolation(arm, violation, progress.preparing)
        }
    }

    private fun observeViolation(arm: Int, violation: Double, preparing: Boolean) {
        if (!violation.isFinite() || violation <= 0.0) return
        val previous = bestViolation[arm]
        if (violation >= previous) return
        bestViolation[arm] = violation
        if (preparing || !previous.isFinite()) return
        val removed = previous - violation
        catchUp[arm] = removed / previous
        // At this pace another turn could cross feasibility, even without a shared record.
        if (removed >= violation) followUp = arm
    }

    fun continuation(candidates: List<Int>): Int? {
        val arm = followUp
        if (arm !in candidates) return null
        // A series of promising descents must still leave the other walks as much time.
        val peers = candidates.sumOf { if (it == arm) 0.0 else elapsedNanos[it].toDouble() }
        return arm.takeIf { elapsedNanos[it] < peers }
    }

    fun timeAllowance(arm: Int, base: Boolean, continuingCore: Boolean): Long {
        val progress = catchUp[arm]
        if (followUp == arm) followUp = -1
        catchUp[arm] = 0.0
        if (base && !continuingCore) return limits.baseMillis
        val family = roster.workers[arm].family
        if (workScheduled || !family.observable) return millis
        return boundedTimeAllowance(arm, family, progress)
    }

    private fun boundedTimeAllowance(arm: Int, family: ArmFamily, progress: Double): Long {
        // A work-limited walk sets the time its local-search peers can actually use on equal terms,
        // while any observable arm paces stalled turns against its least-served live peer. Keep at
        // least a probe for startup and refresh the estimate even when the next turn ends on time.
        var fastest = Double.POSITIVE_INFINITY
        var fastestTime = 0L
        var leastTime = Long.MAX_VALUE
        var ahead = 0
        var livePeers = 0
        var liveWalks = 0
        for (peer in roster.workers.indices) {
            if (roster.retired(peer) || elapsedNanos[peer] == 0L) continue
            leastTime = minOf(leastTime, elapsedNanos[peer])
            livePeers++
            if (roster.workers[peer].family != ArmFamily.LocalSearch) continue
            if (nanosPerWork[peer] < fastest) {
                fastest = nanosPerWork[peer]
                fastestTime = elapsedNanos[peer]
            }
            if (bestViolation[peer] < bestViolation[arm]) ahead++
            liveWalks++
        }
        if (livePeers < 2) return millis
        val millisNanos = millis.milliseconds.inWholeNanoseconds.toDouble()
        val competingWalks = family == ArmFamily.LocalSearch && liveWalks >= 2
        val projected = if (competingWalks) minOf(fastest * work, millisNanos) else millisNanos
        // A stalled observable arm gets at most the time even its least-served peer has had. A
        // productive arm earns back a fraction of the remaining turn in proportion to its last reward.
        val shared = minOf(projected, leastTime.toDouble())
        // Only the nearest challenger can extend a turn on private progress. The leader
        // already earns shared credit and paying every improving walk crowds out fast peers.
        val earned = if (ahead == 1) maxOf(lastReward[arm], progress) else lastReward[arm]
        val rewarded = shared + earned * (projected - shared)
        // A large drop can otherwise let a single descent consume the rest of the run.
        val targetNanos = if (competingWalks && bestViolation[arm].isFinite() && fastestTime > 0L) {
            minOf(rewarded, fastestTime.toDouble())
        } else rewarded
        val targetMillis = ceil(targetNanos / 1.milliseconds.inWholeNanoseconds).toLong()
        return minOf(millis, maxOf(limits.probeMillis, targetMillis))
    }

    fun workAllowance(
        arm: Int,
        base: Boolean,
        continuingCore: Boolean,
        funded: Boolean,
        timeMillis: Long,
    ): Long {
        val rawOrdinary = when {
            continuingCore -> {
                val twiceBase = saturatedAdd(limits.baseWork, limits.baseWork)
                val continuationWork = minOf(limits.maxWork, saturatedAdd(twiceBase, twiceBase))
                maxOf(work, continuationWork)
            }
            base -> limits.baseWork
            funded -> resumptionWork
            else -> work
        }
        val worker = roster.workers[arm]
        val ordinary = if (!continuingCore && hasClausalLearningPeer(arm, worker)) {
            (rawOrdinary * CLAUSAL_PEER_SLICE_WORK_SHARE).toLong().coerceAtLeast(1L)
        } else {
            rawOrdinary
        }
        val isLpArm = worker.backtrackArm?.role == ArmRole.LpBounding || worker.lpTree
        val matureForScaling = rawOrdinary >= limits.maxWork &&
            completedSegments[arm] >= TIMED_BACKTRACK_SCALE_MIN_SEGMENTS &&
            (!isLpArm || lpProved[arm]) &&
            !observedSpatialBnb[arm]
        val rate = nanosPerWork[arm]
        val canScale = !workScheduled && !base && !continuingCore && limits.growth > 1.0 &&
            worker.family == ArmFamily.Backtrack && !worker.auxiliaryProof &&
            matureForScaling && rate.isFinite() && rate > 0.0
        if (!canScale) return ordinary
        // Scale timed backtrack resumption work to cover the offered time slice so fast complete arms do not
        // fragment into short work-capped segments while respecting explicit caller caps and any node budget.
        val targetNanos = timeMillis.milliseconds.inWholeNanoseconds.toDouble()
        val projected = ceil(targetNanos / rate)
        val upper = if (limits.explicitMaxWork) limits.maxWork else MAX_TIMED_BACKTRACK_WORK
        val scaled = if (projected >= upper.toDouble()) {
            upper
        } else {
            projected.toLong().coerceAtLeast(ordinary)
        }
        val budget = nodeBudget
        return if (budget == null) {
            scaled
        } else {
            val budgetCap = maxOf(ordinary, (budget.decisionsLeft() * SEGMENT_REMAINING_SHARE).toLong())
            minOf(scaled, budgetCap)
        }
    }

    // Advance once per parallel round (stride completed ordinary segments) so multi-lane runs grow slices at
    // the same wall-clock pace as single-lane runs instead of `lanes` times faster.
    fun advance(stride: Int = 1) {
        if (++strideProgress < stride.coerceAtLeast(1)) return
        strideProgress = 0
        millis = grow(millis, limits.maxMillis)
        work = resumptionWork
    }

    private fun hasClausalLearningPeer(arm: Int, worker: SchedulingArm): Boolean {
        val peer = when (worker.backtrackArm) {
            BacktrackArm.SatOptimized -> BacktrackArm.ClausalBalanced
            BacktrackArm.ClausalBalanced -> BacktrackArm.SatOptimized
            else -> return false
        }
        return roster.workers.indices.any { other ->
            other != arm && !roster.retired(other) && !isStandbyInactive(other) &&
                roster.workers[other].backtrackArm == peer
        }
    }

    private fun grow(current: Long, cap: Long): Long = (current * limits.growth).toLong().coerceAtMost(cap)
}
