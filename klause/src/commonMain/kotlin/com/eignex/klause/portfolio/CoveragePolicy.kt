package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.stats.LpStats
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark

internal class CoveragePolicy(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
) {
    private val workers = roster.workers
    private val workScheduled = settings.workScheduled
    private val baseSliceWork = settings.slices.baseWork
    private val initialProbeWork = settings.slices.probeWork
    private val minShares = settings.minShares
    private val preIncumbentShares = settings.preIncumbentShares
    private val reservedLp = minShares.indices.singleOrNull { minShares[it] > 0.0 }?.takeIf {
        settings.lanes == 1 && preIncumbentShares.isEmpty() && workers[it].backtrackArm == BacktrackArm.LpDefault
    }
    private var slowLp = false
    private var lending = false
    private var waivedDeficit = 0.0
    private val armNanos = LongArray(workers.size)
    private val activeSince = arrayOfNulls<TimeMark>(workers.size)
    private val armWork = DoubleArray(workers.size)
    private val siblingWork = LongArray(workers.size)

    // The bounded early trial needs initial coverage once, across incumbent and proof-slice accounting resets.
    private val initialCoreCoverage = LongArray(workers.size)
    private var proofStarted = false
    private var totalNanos = 0L
    var chargedWork = 0L
        private set
    private var incumbentElapsed: DoubleArray? = null
    private var incompleteEpochElapsed: DoubleArray? = null
    private var incompleteStaleSegments = 0
    private var pendingIncompleteArm = -1
    private var pendingIncompleteImproved = false
    private var incompleteEpochResetArm = -1

    // The searches a source brings itself have one share together, which counts what one of them spent beforehand.
    private val leading = workers.indices.filter { workers[it].leads }
    private val advance = leading.firstNotNullOfOrNull { workers[it].advance }
    private val nanosBefore = advance?.elapsedNanos() ?: 0L

    // Whether the best solution so far came from one of them.
    private var leaderImproved = false

    private val reservedBudget = settings.continuationBudget.takeIf {
        settings.reserveByNodeBudget && (minShares.isNotEmpty() || preIncumbentShares.isNotEmpty())
    }
    private val armNodeCharges = reservedBudget?.let { LongArray(workers.size) }
    private var totalNodeCharges = 0L

    fun workOf(arm: Int): Double = armWork[arm]

    fun start(arm: Int) {
        activeSince[arm] = settings.timeSource.markNow()
    }

    fun finish(claim: PortfolioClaim, spent: Long) {
        activeSince[claim.arm] = null
        armNanos[claim.arm] += spent
        totalNanos += spent
        if (reservedBudget != null && armNodeCharges != null) {
            val charged = reservedBudget.spent - claim.decisionStart
            armNodeCharges[claim.arm] += charged
            totalNodeCharges += charged
        }
        if (claim.arm == incompleteEpochResetArm) {
            incompleteEpochResetArm = -1
            incompleteEpochElapsed = DoubleArray(workers.size) { elapsedNanos(it) }
        }
    }

    fun charge(claim: PortfolioClaim, work: Long, failed: Boolean): Long {
        val arm = claim.arm
        siblingWork[arm] += minOf(work.coerceAtLeast(0L), Long.MAX_VALUE - siblingWork[arm])
        initialCoreCoverage[arm] += minOf(work.coerceAtLeast(0L), Long.MAX_VALUE - initialCoreCoverage[arm])
        val proofWork = workers[arm].auxiliaryProof && work > 0L
        if ((!proofStarted && claim.improved) || proofWork) siblingWork.fill(0L)
        if (proofWork) proofStarted = true
        // A zero-work pause with no finer accounting still spends its offer. Repayment of
        // earlier atomic overspend can use the whole offer without creating new charges.
        val searchCharge = if (work > 0L || claim.includesWorkRepayment) work else claim.sliceWork
        val checking = if (workScheduled) claim.verificationWork else 0L
        val charge = searchCharge + minOf(checking, Long.MAX_VALUE - searchCharge)
        armWork[arm] += charge
        chargedWork += minOf(charge, Long.MAX_VALUE - chargedWork)
        val preparationOnly = claim.preparing && work <= 0L
        pendingIncompleteArm = if (workers[arm].family.observable && canTaperIncomplete() &&
            arm !in settings.incumbentProbeArms && !failed && !preparationOnly &&
            !claim.turnCapped && claim.fault == null
        ) {
            arm
        } else {
            -1
        }
        pendingIncompleteImproved = claim.improved || claim.acceptedIncumbents > 0L
        settings.diagnostics?.onEvent?.invoke(
            PortfolioEvent.Charged(claim.segment, arm, work, checking, charge, failed),
        )
        return charge
    }

    fun incumbentImproved(arm: Int?) {
        leaderImproved = arm != null && workers[arm].leads
        val snapshot = DoubleArray(workers.size) { elapsedNanos(it) }
        incumbentElapsed = snapshot
        incompleteEpochElapsed = snapshot
        incompleteStaleSegments = 0
        incompleteEpochResetArm = -1
    }

    private fun elapsedNanos(arm: Int): Double =
        if (workScheduled) armWork[arm] else
            armNanos[arm].toDouble() + (activeSince[arm]?.elapsedNow()?.inWholeNanoseconds ?: 0L)

    fun fundedCore(): Int? = if (workScheduled) null else workers.indices.firstOrNull {
        !roster.retired(it) && workers[it].auxiliaryProof &&
            roster[it].coreContinuationGrants > 0L
    }

    fun isCoreCoverageWorker(arm: Int): Boolean = workers[arm].family == ArmFamily.Backtrack &&
        !workers[arm].auxiliaryProof && !workers[arm].improvementOnly && !workers[arm].leads

    // Leaves out the searches a source brings itself while they are ahead of their share, unless nothing else can run.
    // The share is for a search that shows nothing for its turns. One that found the best solution competes by reward.
    // Also tapers stalled incomplete (local search and ALNS) arms when a free complete proof peer is available.
    fun withinShare(eligible: List<Int>): List<Int> {
        val afterLeading = if (leading.isEmpty() || leaderImproved || !aheadOfShare()) {
            eligible
        } else {
            val others = eligible.filter { !workers[it].leads }
            if (others.any(roster::free)) others else eligible
        }
        return withinIncompleteShare(afterLeading)
    }

    // Before feasibility, pool-wide violation reward only credits a new team record; with multiple active
    // pre-incumbent walks a catching-up walk can lower its own violation with zero reward, so pre-incumbent
    // tapering applies only when at most one pre-incumbent incomplete arm is live.
    private fun canTaperIncomplete(): Boolean = incumbentElapsed != null ||
        workers.indices.count {
            !roster.retired(it) && workers[it].family.observable &&
                !workers[it].improvementOnly && !workers[it].startAfterIncumbent
        } <= 1

    private fun incompleteShareCap(): Double? {
        if (!canTaperIncomplete()) return null
        val excess = incompleteStaleSegments - INCOMPLETE_TAPER_STALE_SEGMENTS + 1
        if (excess <= 0 || workers.indices.none { !roster.retired(it) && workers[it].family.observable }) return null
        val decayed = (1.0 - IMPROVEMENT_PROOF_SHARE) / (1 shl minOf(excess, MAX_TAPER_SHIFT))
        return maxOf(INCOMPLETE_TAPER_MIN_SHARE, decayed)
    }

    private fun withinIncompleteShare(eligible: List<Int>): List<Int> {
        val cap = incompleteShareCap() ?: return eligible
        val active = eligible.filter { !roster.retired(it) && !workers[it].auxiliaryProof && !workers[it].leads }
        val hasCompleteProofPeer = active.any {
            roster.free(it) && isCoreCoverageWorker(it) && workers[it].permitsSourceProofs
        }
        val baseline = incompleteEpochElapsed
        var total = 0.0
        var incomplete = 0.0
        if (hasCompleteProofPeer) {
            for (arm in active) {
                val base = baseline?.get(arm) ?: 0.0
                val spent = (elapsedNanos(arm) - base).coerceAtLeast(0.0)
                total += spent
                if (workers[arm].family.observable) incomplete += spent
            }
        }
        val lag = if (workScheduled) baseSliceWork.toDouble()
        else settings.slices.probeMillis.milliseconds.inWholeNanoseconds.toDouble()
        if (!hasCompleteProofPeer || total <= lag || incomplete <= cap * total) return eligible
        val filtered = eligible.filter {
            !workers[it].family.observable || armWork[it] == 0.0 ||
                it in settings.incumbentProbeArms ||
                minShares.getOrElse(it) { 0.0 } > 0.0 ||
                (incumbentElapsed == null && preIncumbentShares.getOrElse(it) { 0.0 } > 0.0)
        }
        return if (filtered.any(roster::free)) filtered else eligible
    }

    private fun aheadOfShare(): Boolean {
        val own = leading.sumOf { elapsedNanos(it) }
        return if (workScheduled) {
            val before = advance?.work ?: 0L
            own + before > CONTINUED_SEARCH_SHARE * (chargedWork.toDouble() + before)
        } else {
            own + (advance?.nanos ?: 0L) > CONTINUED_SEARCH_SHARE * (totalNanos.toDouble() + nanosBefore)
        }
    }

    fun eligibleArms(improving: Boolean, feasibilityComplete: Boolean): List<Int> {
        val available = workers.indices.filter { !workers[it].startAfterIncumbent || feasibilityComplete }
        val first = available.filter { !workers[it].improvementOnly }
        val eligible = if (improving || first.all { roster.retired(it) }) available else first
        val complete = first.filter(::isCoreCoverageWorker)
        val covered = if (proofStarted) {
            val active = complete.filter { !roster.retired(it) }
            var needed = active.fold(0L) { work, _ -> work + minOf(baseSliceWork, Long.MAX_VALUE - work) }
            for (arm in active) needed -= minOf(needed, siblingWork[arm])
            needed == 0L
        } else complete.all { roster.retired(it) || siblingWork[it] >= initialProbeWork }
        val earlyCovered = complete.all { roster.retired(it) || initialCoreCoverage[it] >= initialProbeWork }
        return if (covered) eligible else eligible.filter {
            !workers[it].auxiliaryProof || (earlyCovered &&
                (workers[it].earlyCoreTrial || (!proofStarted && workers[it].retainInitialProofCoverage)))
        }
    }

    fun observeLp(arm: Int, lp: LpStats?, reward: Double) {
        observeIncompleteProgress(arm, reward)
        if (arm != reservedLp || lp == null) return
        // Engines price LP operations differently. Measure in charged work and allow a probe for startup
        // before judging how much of a complete peer's first descent each relaxation costs. Require at least
        // one completed relaxation solve so a multi-segment opening LP is not starved before it finishes.
        val solves = lp.solves.sum
        val afterStartup = armWork[arm] - initialProbeWork
        slowLp = solves > 0.0 && reward == 0.0 && lp.pruned.sum == 0.0 && lp.fixed.sum == 0.0 &&
            lp.cuts.sum == 0.0 && lp.workOps.sum > 0.0 && afterStartup >= initialProbeWork * solves
    }

    private fun observeIncompleteProgress(arm: Int, reward: Double) {
        if (arm != pendingIncompleteArm) return
        pendingIncompleteArm = -1
        if (pendingIncompleteImproved || reward > 0.0) {
            incompleteStaleSegments = 0
            incompleteEpochElapsed = DoubleArray(workers.size) { elapsedNanos(it) }
            incompleteEpochResetArm = arm
        } else if (incompleteStaleSegments < Int.MAX_VALUE) {
            incompleteStaleSegments++
        }
    }

    private fun shortfall(arm: Int, share: Double): Double = when {
        workScheduled -> share * chargedWork - armWork[arm]
        armNodeCharges != null -> share * totalNodeCharges - armNodeCharges[arm]
        else -> share * totalNanos - armNanos[arm]
    }

    private fun lpSubstitute(eligibleArms: List<Int>, improving: Boolean): Int? {
        val lp = reservedLp ?: return null
        val peer = if (slowLp && !improving && lp in eligibleArms && roster.free(lp)) {
            eligibleArms.filter {
                roster.free(it) && isCoreCoverageWorker(it) && workers[it].permitsSourceProofs &&
                    workers[it].backtrackArm?.role != ArmRole.LpBounding
            }.minByOrNull { elapsedNanos(it) }
        } else null
        // Resume the reservation without charging the LP for turns given to its peer.
        if (lending && peer == null) waivedDeficit = maxOf(waivedDeficit, shortfall(lp, minShares[lp]))
        lending = peer != null
        return peer
    }

    fun owedArm(eligibleArms: List<Int>, improving: Boolean): Int? {
        val activeMain = minShares.isNotEmpty() && !(improving && settings.reserveBeforeIncumbentOnly)
        val activePre = preIncumbentShares.isNotEmpty() && !improving
        if (!activeMain && !activePre) return null
        val substitute = lpSubstitute(eligibleArms, improving)
        var owed: Int? = null
        var deficit = 0.0
        for (arm in eligibleArms) {
            if (!roster.free(arm)) continue
            val share = (if (activeMain) minShares[arm] else 0.0) +
                (if (activePre) preIncumbentShares[arm] else 0.0)
            if (share <= 0.0) continue
            val target = if (arm == reservedLp && substitute != null) substitute else arm
            val short = shortfall(target, share) - if (target == reservedLp) waivedDeficit else 0.0
            if (short > deficit) {
                owed = target
                deficit = short
            }
        }
        return owed
    }

    fun owedCompleteArm(eligibleArms: List<Int>, feasibilityComplete: Boolean): Int? {
        if (feasibilityComplete) return null
        val active = eligibleArms.filter { !roster.retired(it) && !workers[it].auxiliaryProof && !workers[it].leads }
        val complete = active.filter { workers[it].family == ArmFamily.Backtrack }
        val free = complete.filter { !roster.busy(it) }
        if (free.isEmpty()) return null
        val elapsed = active.associateWith { elapsedNanos(it) }
        // LNS and local search count as one feasibility family: an LNS bootstrap competes within local search.
        val activeFamilyCount = active.map {
            if (workers[it].family.observable) ArmFamily.LocalSearch else ArmFamily.Backtrack
        }.distinct().size
        val lag = if (workScheduled) baseSliceWork else settings.slices.baseMillis.milliseconds.inWholeNanoseconds
        val covered = (elapsed.values.sum() - lag).coerceAtLeast(0.0)
        val owed = covered / activeFamilyCount / complete.size
        return free.minBy { elapsed.getValue(it) }.takeIf { elapsed.getValue(it) < owed }
    }

    fun owedProofArm(eligibleArms: List<Int>, awaitingTrial: (Int) -> Boolean): Int? {
        val baseline = incumbentElapsed ?: return null
        val active = eligibleArms.filter { !roster.retired(it) && !workers[it].auxiliaryProof && !workers[it].leads }
        val complete = active.filter {
            val worker = workers[it]
            worker.family == ArmFamily.Backtrack && !worker.restartingSearch &&
                !worker.improvementOnly && worker.permitsSourceProofs && roster[it].hasResumableSearch &&
                !awaitingTrial(it)
        }
        val free = complete.filter { !roster.busy(it) }
        if (free.isEmpty()) return null
        val proofPeers = active.count {
            val worker = workers[it]
            worker.family == ArmFamily.Backtrack && !worker.improvementOnly && worker.permitsSourceProofs
        }.coerceAtLeast(complete.size)
        val elapsed = active.associateWith { (elapsedNanos(it) - baseline[it]).coerceAtLeast(0.0) }
        val proofShare = incompleteShareCap()?.let { maxOf(IMPROVEMENT_PROOF_SHARE, 1.0 - it) }
            ?: IMPROVEMENT_PROOF_SHARE
        // Retained exhaustive traversal can close a proof without earning a progress signal. Divide the proof
        // share across all active complete proof workers so a lone non-restarting arm cannot monopolize half
        // the run ahead of restarting proof peers.
        val owed = elapsed.values.sum() * proofShare / proofPeers
        return free.minBy { elapsed.getValue(it) }.takeIf { elapsed.getValue(it) < owed }
    }
}

private const val MAX_TAPER_SHIFT: Int = 30
