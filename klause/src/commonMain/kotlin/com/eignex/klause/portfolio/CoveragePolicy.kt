package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.stats.LpStats
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark

internal class CoveragePolicy(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
    private val isStandbyInactive: (Int) -> Boolean = { false },
) {
    private val workers = roster.workers
    private val workScheduled = settings.workScheduled
    private val baseSliceWork = settings.slices.baseWork
    private val initialProbeWork = settings.slices.probeWork
    private val minShares = settings.minShares
    private val preIncumbentShares = settings.preIncumbentShares
    private val reservedLp = minShares.indices.singleOrNull { minShares[it] > 0.0 }?.takeIf {
        settings.lanes == 1 && preIncumbentShares.getOrElse(it) { 0.0 } == 0.0 &&
            workers[it].backtrackArm == BacktrackArm.LpDefault
    }
    private val preIncumbentReservedLp = reservedLp ?: preIncumbentShares.indices.singleOrNull {
        preIncumbentShares[it] > 0.0
    }?.takeIf {
        settings.lanes == 1 && workers[it].backtrackArm == BacktrackArm.LpDefault
    }
    private var slowLp = false
    private var stalledReservedLp = false
    private var prevReservedLpPruned = 0.0
    private var prevReservedLpFixed = 0.0
    private var productiveReservedLp = false
    private var lpSharedUse = false
    private var lending = false
    private var waivedDeficit = 0.0
    private val armNanos = LongArray(workers.size)
    private val activeSince = arrayOfNulls<TimeMark>(workers.size)
    private val armWork = DoubleArray(workers.size)
    private val siblingWork = LongArray(workers.size)
    private val armRewarded = BooleanArray(workers.size)
    private val armStaleSegments = IntArray(workers.size)
    private val bestViolation = DoubleArray(workers.size) { Double.POSITIVE_INFINITY }
    private val initialViolation = DoubleArray(workers.size) { Double.NaN }
    private var lastIncumbentArm = -1

    // The bounded early trial needs initial coverage once, across incumbent and proof-slice accounting resets.
    private val initialCoreCoverage = LongArray(workers.size)
    private var proofStarted = false
    private var totalNanos = 0L
    var chargedWork = 0L
        private set
    private var incumbentElapsed: DoubleArray? = null
    private var incompleteEpochElapsed: DoubleArray? = null
    private var incompleteStaleSegments = 0
    private var pendingObservableArm = -1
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

    fun elapsedOf(arm: Int): Double = elapsedNanos(arm)

    // Before the first incumbent, complete-search arms ordinarily split discretionary turns by least elapsed effort.
    // When a single-lane reserved LP arm has proved LP productivity and is not stalled, comparing raw elapsed effort
    // against unreserved peers turns its reservation into a ceiling because the reserved arm always leads on elapsed
    // effort; let it take discretionary complete turns once peer coverage is satisfied.
    fun completeSelectionCost(arm: Int): Double =
        if (isProductiveReservedLp(arm)) Double.NEGATIVE_INFINITY else elapsedNanos(arm)

    fun observeLpEvidence(arm: Int, hasEvidence: Boolean) {
        if (arm == preIncumbentReservedLp) productiveReservedLp = hasEvidence
    }

    fun handleClosed(arm: Int) {
        if (arm == preIncumbentReservedLp) {
            productiveReservedLp = false
            stalledReservedLp = false
            prevReservedLpPruned = 0.0
            prevReservedLpFixed = 0.0
        }
    }

    private fun isProductiveReservedLp(arm: Int): Boolean =
        arm == preIncumbentReservedLp && incumbentElapsed == null &&
            productiveReservedLp && !slowLp && !stalledReservedLp

    private fun activeProductiveReservedLp(eligibleArms: List<Int>): Int? =
        preIncumbentReservedLp?.takeIf { lp ->
            isProductiveReservedLp(lp) && !roster.retired(lp) && lp in eligibleArms
        }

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
        val observableEligible = workers[arm].family.observable &&
            arm !in settings.incumbentProbeArms && !failed && !preparationOnly &&
            !claim.turnCapped && claim.fault == null
        pendingObservableArm = if (observableEligible) arm else -1
        pendingIncompleteArm = if (observableEligible && canTaperIncomplete()) arm else -1
        pendingIncompleteImproved = claim.improved || claim.acceptedIncumbents > 0L
        settings.diagnostics?.onEvent?.invoke(
            PortfolioEvent.Charged(claim.segment, arm, work, checking, charge, failed),
        )
        return charge
    }

    fun incumbentImproved(arm: Int?) {
        leaderImproved = arm != null && workers[arm].leads
        lastIncumbentArm = arm ?: -1
        val firstIncumbent = incumbentElapsed == null
        val snapshot = DoubleArray(workers.size) { elapsedNanos(it) }
        incumbentElapsed = snapshot
        if (firstIncumbent) {
            armRewarded.fill(false)
            armStaleSegments.fill(0)
            bestViolation.fill(Double.POSITIVE_INFINITY)
            initialViolation.fill(Double.NaN)
        }
        if (firstIncumbent || arm == null || workers[arm].family.observable) {
            incompleteEpochElapsed = snapshot
            incompleteStaleSegments = 0
            incompleteEpochResetArm = -1
        }
    }

    fun startImprovementPhase() {
        armRewarded.fill(false)
        armStaleSegments.fill(0)
        bestViolation.fill(Double.POSITIVE_INFINITY)
        initialViolation.fill(Double.NaN)
    }

    private fun elapsedNanos(arm: Int): Double =
        if (workScheduled) armWork[arm] else
            armNanos[arm].toDouble() + (activeSince[arm]?.elapsedNow()?.inWholeNanoseconds ?: 0L)

    fun fundedCore(): Int? = if (workScheduled) null else workers.indices.firstOrNull {
        !roster.retired(it) && !isStandbyInactive(it) && workers[it].auxiliaryProof &&
            roster[it].coreContinuationGrants > 0L
    }

    fun isCoreCoverageWorker(arm: Int): Boolean = !isStandbyInactive(arm) &&
        workers[arm].family == ArmFamily.Backtrack &&
        !workers[arm].auxiliaryProof && !workers[arm].improvementOnly && !workers[arm].leads

    // A strongly reserved complete proof peer (such as a route complete arm holding > IMPROVEMENT_PROOF_SHARE)
    // with zero post-incumbent reward already claims most of the run; do not taper neighborhood search further
    // until it demonstrates bound or incumbent progress.
    private fun eligibleTaperBeneficiary(arm: Int, requireFree: Boolean): Boolean =
        !roster.retired(arm) && (!requireFree || !roster.busy(arm)) &&
            isCoreCoverageWorker(arm) && workers[arm].permitsSourceProofs &&
            (incumbentElapsed == null || minShares.getOrElse(arm) { 0.0 } <= IMPROVEMENT_PROOF_SHARE ||
                armRewarded[arm])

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
            !roster.retired(it) && !isStandbyInactive(it) && workers[it].family.observable &&
                !workers[it].improvementOnly && !workers[it].startAfterIncumbent
        } <= 1

    private fun hasSubstantialViolationProgress(arm: Int): Boolean {
        val initial = initialViolation[arm]
        val best = bestViolation[arm]
        return initial.isFinite() && initial > 0.0 && best.isFinite() &&
            (initial - best) / initial >= FAST_START_VIOLATION_PROGRESS
    }

    private fun incompleteShareCap(): Double? {
        if (!canTaperIncomplete()) return null
        val excess = incompleteStaleSegments - INCOMPLETE_TAPER_STALE_SEGMENTS + 1
        if (excess <= 0 || workers.indices.none {
                !roster.retired(it) && !isStandbyInactive(it) && workers[it].family.observable
            }
        ) return null
        val decayed = (1.0 - IMPROVEMENT_PROOF_SHARE) / (1 shl minOf(excess, MAX_TAPER_SHIFT))
        return maxOf(INCOMPLETE_TAPER_MIN_SHARE, decayed)
    }

    private fun withinIncompleteShare(eligible: List<Int>): List<Int> {
        val cap = incompleteShareCap() ?: return eligible
        val active = eligible.filter { !roster.retired(it) && !workers[it].auxiliaryProof && !workers[it].leads }
        val hasCompleteProofPeer = active.any { eligibleTaperBeneficiary(it, requireFree = true) }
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
                it in settings.incumbentProbeArms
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
        val available = workers.indices.filter {
            !isStandbyInactive(it) && (!workers[it].startAfterIncumbent || feasibilityComplete)
        }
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

    fun observeIdleCredit(arm: Int, credit: Map<String, Double>, reward: Double) {
        if (reward > 0.0) armRewarded[arm] = true
        if (arm == preIncumbentReservedLp && (Signal.CutUses.name in credit || Signal.BoundUses.name in credit)) {
            lpSharedUse = true
        }
    }

    fun observeSegment(arm: Int, lp: LpStats?, violation: Double?, reward: Double) {
        if (reward > 0.0) armRewarded[arm] = true
        val loweredViolation = if (incumbentElapsed == null && violation != null &&
            violation.isFinite() && violation < bestViolation[arm]
        ) {
            val improved = bestViolation[arm].isFinite()
            if (!initialViolation[arm].isFinite()) initialViolation[arm] = violation
            bestViolation[arm] = violation
            improved
        } else {
            false
        }
        if (arm == pendingObservableArm) {
            pendingObservableArm = -1
            if (pendingIncompleteImproved || reward > 0.0 || loweredViolation) {
                armStaleSegments[arm] = 0
            } else if (armStaleSegments[arm] < Int.MAX_VALUE) {
                armStaleSegments[arm]++
            }
        }
        observeIncompleteProgress(arm, reward, loweredViolation)
        if (arm != preIncumbentReservedLp || lp == null) return
        // Engines price LP operations differently. Measure in charged work and allow startup probe work before
        // judging how much of a complete peer's descent each relaxation costs, including opening solves that
        // stall past SLOW_LP_OPENING_PROBES without pruning, fixings, shared uses, or reward.
        val solves = lp.solves.sum
        val afterStartup = armWork[arm] - initialProbeWork
        val lpWork = lp.workOps.sum + lp.rootWorkOps.sum + lp.componentWorkOps.sum + lp.standaloneWorkOps.sum
        val fixed = lp.fixed.sum + lp.rootReducedCostFixes.sum
        val requiredAfterStartup = initialProbeWork * maxOf(solves, SLOW_LP_OPENING_PROBES.toDouble())
        val hadSharedUse = lpSharedUse
        lpSharedUse = false
        val freshDeduction = lp.pruned.sum > prevReservedLpPruned || fixed > prevReservedLpFixed
        prevReservedLpPruned = maxOf(prevReservedLpPruned, lp.pruned.sum)
        prevReservedLpFixed = maxOf(prevReservedLpFixed, fixed)
        val slowSolve = reward == 0.0 && !hadSharedUse && lpWork > 0.0 && afterStartup >= requiredAfterStartup
        slowLp = slowSolve && lp.pruned.sum == 0.0 && fixed == 0.0
        stalledReservedLp = slowSolve && !freshDeduction
    }

    @Suppress("LongParameterList")
    fun shouldRetireDedicatedIncomplete(
        arm: Int,
        claim: PortfolioClaim,
        eligibleArms: List<Int>,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): Boolean {
        val candidate = settings.lanes > 1 && workers[arm].family.observable &&
            arm !in settings.incumbentProbeArms && !failed && !initializationCancelled && !turnInterrupted &&
            claim.fault == null && !claim.improved && claim.acceptedIncumbents == 0L && !claim.preparing &&
            !(workers[arm].family == ArmFamily.Lns && incumbentElapsed == null) &&
            armStaleSegments[arm] >= DEDICATED_INCOMPLETE_RETIRE_SEGMENTS
        if (!candidate) return false
        val activeArms = eligibleArms.count { !roster.retired(it) && !workers[it].auxiliaryProof }
        return activeArms <= settings.lanes &&
            eligibleArms.any { other -> other != arm && eligibleTaperBeneficiary(other, requireFree = false) }
    }

    private fun observeIncompleteProgress(arm: Int, reward: Double, loweredViolation: Boolean) {
        if (arm != pendingIncompleteArm) return
        pendingIncompleteArm = -1
        if (pendingIncompleteImproved || reward > 0.0 || loweredViolation) {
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

    private fun isLendingRouteCompleteShare(arm: Int, eligibleArms: List<Int>, improving: Boolean): Boolean =
        improving && incumbentElapsed != null && isCoreCoverageWorker(arm) &&
            minShares.getOrElse(arm) { 0.0 } > IMPROVEMENT_PROOF_SHARE && !armRewarded[arm] &&
            eligibleArms.any { other ->
                other != arm && !roster.retired(other) && workers[other].family.observable &&
                    (armRewarded[other] || other == lastIncumbentArm) &&
                    armStaleSegments[other] < INCOMPLETE_TAPER_STALE_SEGMENTS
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
            if (workers[arm].family.observable && armStaleSegments[arm] >= INCOMPLETE_TAPER_STALE_SEGMENTS) continue
            val mainShare = if (activeMain) {
                val raw = minShares[arm]
                if (isLendingRouteCompleteShare(arm, eligibleArms, improving)) {
                    minOf(raw, ROUTE_COMPLETE_LENT_SHARE)
                } else {
                    raw
                }
            } else {
                0.0
            }
            val baseShare = mainShare + (if (activePre) preIncumbentShares[arm] else 0.0)
            val share = if (baseShare > 0.0 && !improving && isProductiveReservedLp(arm)) {
                maxOf(baseShare, PRODUCTIVE_LP_PRE_INCUMBENT_SHARE)
            } else {
                baseShare
            }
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

    fun owedPreIncumbentObservableArm(eligibleArms: List<Int>, feasibilityComplete: Boolean): Int? {
        if (feasibilityComplete || incumbentElapsed != null) return null
        val active = eligibleArms.filter { !roster.retired(it) && !workers[it].auxiliaryProof && !workers[it].leads }
        if (active.none { workers[it].family == ArmFamily.Backtrack }) return null
        val observable = active.filter { workers[it].family.observable }
        val freeImproving = observable.filter {
            !roster.busy(it) && hasSubstantialViolationProgress(it) &&
                armStaleSegments[it] <= PRE_INCUMBENT_ACTIVE_OBSERVABLE_MAX_STALE
        }
        if (freeImproving.isEmpty()) return null
        val elapsed = active.associateWith { elapsedNanos(it) }
        val lag = if (workScheduled) baseSliceWork else settings.slices.baseMillis.milliseconds.inWholeNanoseconds
        val covered = (elapsed.values.sum() - lag).coerceAtLeast(0.0)
        val observableElapsed = observable.sumOf { elapsed.getValue(it) }
        val owed = covered * PRE_INCUMBENT_ACTIVE_OBSERVABLE_SHARE
        return freeImproving.minBy { elapsed.getValue(it) }.takeIf { observableElapsed < owed }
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
        val productiveLp = activeProductiveReservedLp(active)
        val candidate = free.minBy { elapsed.getValue(it) }
        val floor = if (productiveLp != null && candidate != productiveLp) {
            val nonLpPeers = (complete.size - 1).coerceAtLeast(1)
            minOf(owed, covered * PRODUCTIVE_LP_PEER_COMPLETE_SHARE / nonLpPeers)
        } else {
            owed
        }
        return candidate.takeIf { elapsed.getValue(it) < floor }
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
        val canExpandProof = active.any { eligibleTaperBeneficiary(it, requireFree = false) }
        val lendingRoute = free.all { isLendingRouteCompleteShare(it, eligibleArms, improving = true) }
        val proofShare = when {
            lendingRoute -> minOf(IMPROVEMENT_PROOF_SHARE, ROUTE_COMPLETE_LENT_SHARE)
            canExpandProof -> incompleteShareCap()?.let { maxOf(IMPROVEMENT_PROOF_SHARE, 1.0 - it) }
                ?: IMPROVEMENT_PROOF_SHARE
            else -> IMPROVEMENT_PROOF_SHARE
        }
        // Retained exhaustive traversal can close a proof without earning a progress signal. Divide the proof
        // share across all active complete proof workers so a lone non-restarting arm cannot monopolize half
        // the run ahead of restarting proof peers.
        val owed = elapsed.values.sum() * proofShare / proofPeers
        return free.minBy { elapsed.getValue(it) }.takeIf { elapsed.getValue(it) < owed }
    }
}

private const val MAX_TAPER_SHIFT: Int = 30
