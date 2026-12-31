package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioProgress
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.PortfolioPhase
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.util.numbers.saturatedAdd

internal class ArmRetirement(val arm: Int, val cause: String)

internal class SegmentSettlement(val reward: Double, val retirement: ArmRetirement?)

internal class TurnCap(
    val workLeft: Long,
    val decisionLeft: Long,
    val millisLeft: Long,
)

// One invocation, serialized by the coordinator. Only the coordinator can change lane or handle ownership.
internal class PortfolioScheduler(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
    bandit: UnivariateBandit,
    private val publish: (PortfolioProgress) -> Unit = {},
) {
    private val workers = roster.workers
    private val standbyPromoted = BooleanArray(workers.size)
    private val standbyZeroWorkSegments = IntArray(workers.size)
    private var lpRetiredForStandby = false
    private fun isStandbyInactive(arm: Int): Boolean = workers[arm].standbyForLp && !standbyPromoted[arm]
    private val probed = BooleanArray(workers.size)
    private val probeWorkLeft = LongArray(workers.size) { settings.slices.probeWork }
    private val probeMillisLeft = LongArray(workers.size) { settings.slices.probeMillis }
    private fun isProbeTimeCompleted(arm: Int): Boolean =
        !settings.workScheduled && probed[arm] && probeMillisLeft[arm] <= 0L
    private val coverage = CoveragePolicy(roster, settings, ::isStandbyInactive, ::isProbeTimeCompleted)
    private val continuations = ContinuationPolicy(roster, settings)
    private val trials = AuxiliaryTrialPolicy(workers.size, settings)
    private val rewards = RewardSettlement(roster, bandit, settings)
    private val ladder = SliceLadder(roster, settings)
    private val hasRetirableLp = workers.indices.any { arm ->
        workers[arm].backtrackArm?.role == ArmRole.LpBounding && workers.indices.any { other ->
            other != arm && workers[other].family == ArmFamily.Backtrack &&
                !workers[other].auxiliaryProof && !workers[other].improvementOnly && !workers[other].leads &&
                !workers[other].standbyForLp && workers[other].permitsSourceProofs &&
                workers[other].backtrackArm?.role != ArmRole.LpBounding
        }
    }
    private val hasTaperableIncomplete = workers.any { it.family.observable } && workers.any {
        it.family == ArmFamily.Backtrack && !it.auxiliaryProof && !it.improvementOnly && !it.leads &&
            !it.standbyForLp && it.permitsSourceProofs
    }
    private val dedicated = settings.diagnostics == null && settings.lanes == workers.size &&
        workers.none { it.startAfterIncumbent || it.improvementOnly || it.auxiliaryProof || it.standbyForLp } &&
        (settings.lanes == 1 || (!hasRetirableLp && !hasTaperableIncomplete))
    private val earlyCoreTrials = workers.indices.filter { workers[it].earlyCoreTrial }
    private val firstWitnessArms = workers.indices.filter { workers[it].firstWitnessOnly }
    private val lpRetirement = LpRetirementPolicy(roster, settings, dedicated, ::isStandbyInactive)
    private val fastStart = SingleCoreFastStart(roster, settings, dedicated)
    private var segmentIndex = 0L
    private var feasibilityComplete = false
    private val improving get() = rewards.improving
    private val phase get() = if (feasibilityComplete) PortfolioPhase.IMPROVEMENT else PortfolioPhase.FEASIBILITY

    val chargedWork get() = coverage.chargedWork
    val workLimitReached get() = settings.diagnostics?.let { chargedWork >= it.workLimit } == true

    fun endFeasibilityCoverage() {
        feasibilityComplete = true
    }

    // The [arm] whose solution is the best so far, or null for one from outside the pool.
    fun incumbentImproved(arm: Int? = null) = coverage.incumbentImproved(arm)

    fun startImprovementPhase() {
        rewards.startImprovementPhase()
        ladder.resetRewards()
        coverage.startImprovementPhase()
    }

    fun recordAcceptedImprovement(claim: PortfolioClaim) = continuations.recordAcceptedImprovement(claim)

    fun paused(claim: PortfolioClaim, openingConsumedSlice: Boolean, noMoves: Boolean) {
        val arm = claim.arm
        val snapshot = roster[arm]
        if (claim.improved && snapshot.canContinuePreparation) continuations.continuePreparation(arm)
        val unstarted = workers[arm].family == ArmFamily.LocalSearch && noMoves
        if (!improving && (openingConsumedSlice || snapshot.preparationPending || unstarted)) {
            continuations.revisitPreparation(arm)
        }
    }

    fun handleClosed(arm: Int) {
        continuations.releaseDecisions(arm)
        ladder.handleClosed(arm)
        coverage.handleClosed(arm)
        lpRetirement.handleClosed(arm)
    }

    fun reseedAllowed(arm: Int): Boolean = !roster.retired(arm) &&
        !(feasibilityComplete && workers[arm].firstWitnessOnly) && !(improving && trials.awaiting(arm))

    fun retirements(): List<ArmRetirement> {
        val result = ArrayList<ArmRetirement>()
        if (feasibilityComplete && firstWitnessArms.isNotEmpty()) {
            firstWitnessArms.filter(roster::free).mapTo(result) { ArmRetirement(it, "first-witness") }
        }
        val hasActiveNonStandby = workers.indices.any { !roster.retired(it) && !workers[it].standbyForLp }
        if (!hasActiveNonStandby) {
            workers.indices.filter { isStandbyInactive(it) && roster.free(it) }
                .mapTo(result) { ArmRetirement(it, "standby-unused") }
        } else if (lpRetiredForStandby) {
            promoteStandbyIfUnderfilled()
        }
        return result
    }

    // Promote a standby complete arm only when retiring an LP lane leaves fewer active arms than parallel lanes;
    // on a single lane or an already saturated multi-core pool, surviving peers already fill every core.
    private fun promoteStandbyIfUnderfilled(excludingArm: Int = -1) {
        if (settings.lanes <= 1) return
        val activeRunnable = workers.indices.count {
            it != excludingArm && !roster.retired(it) && !isStandbyInactive(it) &&
                (!workers[it].startAfterIncumbent || feasibilityComplete) &&
                (!workers[it].improvementOnly || improving)
        }
        if (activeRunnable >= settings.lanes) return
        val standby = workers.indices.firstOrNull { isStandbyInactive(it) && !roster.retired(it) } ?: return
        standbyPromoted[standby] = true
    }

    @Suppress("LongParameterList")
    private fun settleStandbySpin(
        arm: Int,
        claim: PortfolioClaim,
        work: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): ArmRetirement? {
        if (!workers[arm].standbyForLp) return null
        if (work > 0L || claim.repaidWork > 0L || claim.includesWorkRepayment) {
            standbyZeroWorkSegments[arm] = 0
            return null
        }
        val spinning = standbyPromoted[arm] && !failed && !initializationCancelled && !turnInterrupted &&
            claim.fault == null && !claim.closedProof && !claim.improved && claim.acceptedIncumbents == 0L
        if (!spinning) return null
        standbyZeroWorkSegments[arm]++
        return if (standbyZeroWorkSegments[arm] >= STANDBY_ZERO_WORK_RETIRE_SEGMENTS) {
            ArmRetirement(arm, "standby-stalled")
        } else {
            null
        }
    }

    fun claim(lane: Int, turnCap: TurnCap? = null, available: ((Int) -> Boolean)? = null): PortfolioClaim? {
        if (workLimitReached) return null
        val admitted = coverage.eligibleArms(improving, feasibilityComplete)
        val runnable = if (available == null) admitted else admitted.filter(available)
        val dedicatedLane = dedicated && available == null
        val eligible = if (dedicatedLane) runnable else coverage.withinShare(runnable)
        val earlyCore = if (dedicatedLane) null else earlyCoreTrials.firstOrNull { it in eligible && roster.free(it) }
        val fastStartArm = if (dedicatedLane || earlyCore != null) null else fastStart.activeArm(eligible)
        val coldCandidates = if (dedicatedLane) emptyList() else eligible.filter { !probed[it] && roster.free(it) }
        val warmEligible = if (fastStart.enabled && coldCandidates.isNotEmpty()) {
            eligible.filter { probed[it] }
        } else {
            eligible
        }
        val hasFreeWarm = warmEligible.any(roster::free)
        val probe = if (dedicatedLane || !fastStart.allowColdWakeup(fastStartArm, coldCandidates, hasFreeWarm)) {
            null
        } else {
            coldCandidates.minByOrNull { probeOrder(workers[it]) }
        }
        val pool = if (fastStart.enabled && probe == null && hasFreeWarm) warmEligible else eligible
        val allProbed = eligible.none { !probed[it] && !roster.retired(it) }
        val canRevisit = !dedicatedLane && !improving && earlyCore == null && fastStartArm == null &&
            probe == null && allProbed
        val revisit = if (canRevisit) continuations.revisit(pool) else null
        val priority = if (dedicatedLane) lane else earlyCore ?: fastStartArm ?: probe
            ?: coverage.owedArm(pool, improving)
            ?: coverage.owedCompleteArm(pool, feasibilityComplete)
            ?: coverage.owedPreIncumbentObservableArm(pool, feasibilityComplete)
            ?: revisit
            ?: priorityPick(pool)
        val reserve = if (priority == null) continuations.reserve(pool, ladder.resumptionWork) else null
        val arm = priority ?: reserve?.takeIf { it.funded }?.arm
            ?: rewards.pick(pool, coverage::completeSelectionCost, ladder)
        if (arm < 0 || arm !in eligible || !roster.free(arm)) return null
        val revisiting = continuations.selected(arm, canRevisit)
        val initialProbe = !dedicatedLane && !probed[arm]
        val fastStartTurn = fastStartArm == arm || (initialProbe && fastStart.begin(arm))
        val probing = initialProbe || fastStartTurn || (improving && trials.needsProbe(arm))
        return grant(arm, eligible, dedicatedLane, initialProbe, fastStartTurn, probing, revisiting, reserve, turnCap)
    }

    private fun probeOrder(worker: SchedulingArm): Int = when {
        worker.leads && worker.advance == null -> 0
        !worker.auxiliaryProof && !worker.improvementOnly -> 1
        worker.auxiliaryProof -> 2
        else -> 3
    }

    private fun priorityPick(eligible: List<Int>): Int? {
        val funded = coverage.fundedCore()
        if (funded != null && funded !in eligible) {
            eligible.filter { coverage.isCoreCoverageWorker(it) && roster.free(it) }
                .minByOrNull(coverage::elapsedOf)?.let { return it }
        }
        eligible.firstOrNull { workers[it].auxiliaryProof && roster.free(it) }?.let { return it }
        if (improving) eligible.firstOrNull { trials.pending(it) && roster.free(it) }?.let { return it }
        return coverage.owedProofArm(eligible, trials::awaiting) ?: continuations.priority(eligible, segmentIndex)
    }

    @Suppress("LongParameterList")
    private fun grant(
        arm: Int,
        eligible: List<Int>,
        dedicatedLane: Boolean,
        initialProbe: Boolean,
        fastStartTurn: Boolean,
        probing: Boolean,
        revisiting: Boolean,
        reserve: DecisionReserve?,
        turnCap: TurnCap?,
    ): PortfolioClaim {
        val fundedCoverage = coverage.fundedCore() != null && coverage.isCoreCoverageWorker(arm)
        val base = probing || revisiting || workers[arm].auxiliaryProof || fundedCoverage
        val continuingCore = workers[arm].auxiliaryProof && roster[arm].coreContinuationGrants > 0L
        val time = ladder.timeAllowance(arm, base, continuingCore)
        val ordinary = ladder.workAllowance(arm, base, continuingCore, reserve?.funded == true, time)
        val allowance = settings.diagnostics?.let { minOf(ordinary, it.workLimit - chargedWork) } ?: ordinary
        val auxiliary = improving && trials.awaiting(arm)
        val baseTime = if (auxiliary) trials.capMillis(arm, roster[arm].preparationPending, time) else time
        val baseWork = if (auxiliary) trials.capWork(arm, allowance) else allowance
        val probeWork = when {
            initialProbe -> minOf(baseWork, probeWorkLeft[arm].coerceAtLeast(1L))
            fastStartTurn -> minOf(baseWork, fastStart.remainingWork().coerceAtLeast(1L))
            else -> baseWork
        }
        val probeTime = when {
            settings.workScheduled -> baseTime
            initialProbe -> minOf(baseTime, probeMillisLeft[arm].coerceAtLeast(1L))
            fastStartTurn -> minOf(baseTime, settings.slices.probeMillis, fastStart.remainingMillis().coerceAtLeast(1L))
            else -> baseTime
        }
        val hasDecisionBudget = turnCap != null && turnCap.decisionLeft < Long.MAX_VALUE
        val whole = dedicatedLane && (turnCap == null || (hasDecisionBudget && !workers[arm].acceptsInstructionBudget))
        val cappedWork = if (turnCap == null) probeWork else when {
            workers[arm].acceptsInstructionBudget -> minOf(probeWork, turnCap.workLeft, turnCap.decisionLeft)
            hasDecisionBudget -> probeWork
            else -> minOf(probeWork, turnCap.workLeft)
        }
        val cappedTime = if (turnCap == null || settings.workScheduled) probeTime
        else minOf(probeTime, turnCap.millisLeft.coerceAtLeast(1L))
        coverage.start(arm)
        return PortfolioClaim(
            settings.timeSource,
            arm,
            probing,
            cappedTime,
            cappedWork,
            whole = whole,
            probeFraction = if (probing) initialProbeFraction(arm,
                eligible.filter { !workers[it].auxiliaryProof }, settings.initialProbeWeights) else 1.0,
            preparationRevisit = revisiting,
            segment = segmentIndex++,
            decisionReserve = reserve?.takeIf { arm != it.arm }?.demand,
            decisionStart = settings.continuationBudget?.spent ?: 0L,
            selectedPhase = phase,
            turnCapped = turnCap != null && (cappedWork < probeWork || cappedTime < probeTime),
            initialProbe = initialProbe,
            fullSliceWork = baseWork,
            fullSliceMillis = baseTime,
        )
    }

    fun finish(claim: PortfolioClaim, spent: Long) = coverage.finish(claim, spent)

    fun credit(arm: Int, signal: Signal, amount: Double) = rewards.ledgerFor(arm).credit(arm, signal, amount)

    @Suppress("LongParameterList")
    fun settle(
        claim: PortfolioClaim,
        stats: SolveStats?,
        newSearch: Boolean,
        work: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean = false,
    ): SegmentSettlement {
        val arm = claim.arm
        val wasProbed = probed[arm]
        if (claim.closedProof) credit(arm, Signal.ProofClosure, 1.0)
        val charge = coverage.charge(claim, work, failed)
        chargeProbeMillis(claim)
        if (claim.initialProbe) settleInitialProbe(claim, charge, failed, initializationCancelled, turnInterrupted)
        rewards.observe(arm, newSearch, stats)
        if (!failed && claim.fault == null && stats?.lp?.scheduling?.hasVariableCommit == true) {
            continuations.recordNumericalChoice(claim)
        }
        if (!failed) continuations.recordDecisionContinuation(claim, work)
        val paidWork = if (settings.workScheduled) charge else work
        val progress = rewards.settle(claim, work, paidWork, failed)
        publish(progress)
        val reward = rewards.rewardFor(progress)
        coverage.observeSegment(arm, stats?.lp, stats?.ls?.incumbentViolation, reward)
        val trial = trials.settle(claim, progress, charge)
        val ordinary = trial == TrialSettlement.Ordinary && !workers[arm].auxiliaryProof
        if (ordinary) rewards.update(claim, progress, paidWork, reward, initializationCancelled)
        rewards.settleIdle(claim, progress, phase) { idle ->
            publish(idle)
            coverage.observeIdleCredit(idle.arm, idle.credit, idle.ordinaryReward)
            lpRetirement.observeIdleCredit(idle)
            coverage.observeLpEvidence(idle.arm, lpRetirement.hasActiveLpProgress(idle.arm))
            if (idle.ordinaryReward > 0.0) trials.credit(idle.arm)
        }
        val eligibleAfter = coverage.eligibleArms(improving, feasibilityComplete)
        if (ordinary && !claim.probing && !claim.preparationRevisit && !claim.turnCapped && !turnInterrupted) {
            val activeArms = eligibleAfter.count {
                !roster.retired(it) && !workers[it].auxiliaryProof
            }
            ladder.advance(minOf(settings.lanes, activeArms).coerceAtLeast(1))
        }
        val lpExit = lpRetirement.settle(
            claim, stats, progress, newSearch, work, charge, failed, initializationCancelled, turnInterrupted,
        )
        coverage.observeLpEvidence(arm, lpRetirement.hasActiveLpProgress(arm))
        if (ordinary && !claim.turnCapped && !turnInterrupted && !initializationCancelled) {
            ladder.observe(
                progress,
                if (improving) null else stats?.ls?.incumbentViolation,
                backend = stats?.run?.backend,
                lpProductive = lpRetirement.hasLpEvidence(arm),
            )
        }
        if (lpExit != null) lpRetiredForStandby = true
        val standbyExit = if (lpExit == null) {
            settleStandbySpin(arm, claim, work, failed, initializationCancelled, turnInterrupted)
        } else {
            null
        }
        val incompleteExit = if (lpExit == null && standbyExit == null && coverage.shouldRetireDedicatedIncomplete(
                arm, claim, eligibleAfter, failed, initializationCancelled, turnInterrupted,
            )
        ) {
            ArmRetirement(arm, "incomplete-stalled")
        } else {
            null
        }
        val retirement = trial.trialExit?.let { ArmRetirement(arm, it) } ?: lpExit ?: standbyExit ?: incompleteExit
        if (lpRetiredForStandby && retirement != null && !turnInterrupted) {
            promoteStandbyIfUnderfilled(excludingArm = retirement.arm)
        }
        if (fastStart.settle(claim, progress, work, charge, wasProbed, probed[arm], failed, initializationCancelled,
                turnInterrupted, retiredNow = retirement != null)
        ) {
            probed[arm] = true
            probeWorkLeft[arm] = 0L
            probeMillisLeft[arm] = 0L
        }
        return SegmentSettlement(reward, retirement)
    }

    private fun settleInitialProbe(
        claim: PortfolioClaim,
        charge: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ) {
        val arm = claim.arm
        val probeCharge = fastStart.probeWorkCharged(claim, charge)
        probeWorkLeft[arm] = (probeWorkLeft[arm] - probeCharge).coerceAtLeast(0L)
        val probeExhausted = probeWorkLeft[arm] <= 0L ||
            (!settings.workScheduled && probeMillisLeft[arm] <= 0L)
        if (!turnInterrupted || failed || initializationCancelled || probeExhausted) {
            probed[arm] = true
        }
    }

    private fun chargeProbeMillis(claim: PortfolioClaim) {
        if (settings.workScheduled) return
        val arm = claim.arm
        if (probeMillisLeft[arm] <= 0L) return
        val elapsedMs = fastStart.probeMillisCharged(claim)
        probeMillisLeft[arm] = (probeMillisLeft[arm] - elapsedMs).coerceAtLeast(0L)
    }

    fun foldedLp(lp: LpStats): LpStats = continuations.folded(lp)

    val ledger get() = rewards.ledger
    val proofLedger get() = rewards.proofLedger ?: rewards.ledger
}

private const val NANOS_PER_MILLI: Long = 1_000_000L

private class LpRetirementPolicy(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
    private val dedicated: Boolean,
    private val isStandbyInactive: (Int) -> Boolean,
) {
    private val workers = roster.workers
    private val declinedSegments = IntArray(workers.size)
    private val unproductiveSegments = IntArray(workers.size)
    private val lpStaleSegments = IntArray(workers.size)
    private val prevPruned = DoubleArray(workers.size)
    private val prevFixed = DoubleArray(workers.size)
    private val prevBackjumps = DoubleArray(workers.size)
    private val prevRootBound = DoubleArray(workers.size) { Double.NaN }
    private val prevBnbNodes = DoubleArray(workers.size)
    private val prevLpSolves = DoubleArray(workers.size)
    private val cspFirstSolveGranted = BooleanArray(workers.size)
    private val idleSharedUse = BooleanArray(workers.size)
    private val lpEvidence = BooleanArray(workers.size)

    fun hasLpEvidence(arm: Int): Boolean = lpEvidence[arm]

    fun hasActiveLpProgress(arm: Int): Boolean =
        lpEvidence[arm] && lpStaleSegments[arm] < LP_RESERVED_UNPRODUCTIVE_SEGMENTS

    fun handleClosed(arm: Int) {
        resetBaseline(arm)
    }

    fun observeIdleCredit(idle: PortfolioProgress) {
        if (Signal.CutUses.name in idle.credit || Signal.BoundUses.name in idle.credit) {
            idleSharedUse[idle.arm] = true
            if (isLpBoundingArm(idle.arm)) {
                lpEvidence[idle.arm] = true
                lpStaleSegments[idle.arm] = 0
            }
        }
    }

    @Suppress("LongParameterList")
    fun settle(
        claim: PortfolioClaim,
        stats: SolveStats?,
        progress: PortfolioProgress,
        newSearch: Boolean,
        work: Long,
        charge: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): ArmRetirement? {
        if (stats == null) return null
        val arm = claim.arm
        if (!isLpBoundingArm(arm)) return null
        if (newSearch) resetBaseline(arm)
        val declined = checkDeclined(
            arm, claim, stats, progress, work, failed, initializationCancelled, turnInterrupted,
        )
        if (declined != null) return declined
        return checkUnproductive(arm, claim, stats, progress, charge, failed, initializationCancelled, turnInterrupted)
    }

    private fun resetBaseline(arm: Int) {
        declinedSegments[arm] = 0
        unproductiveSegments[arm] = 0
        lpStaleSegments[arm] = 0
        prevPruned[arm] = 0.0
        prevFixed[arm] = 0.0
        prevBackjumps[arm] = 0.0
        prevRootBound[arm] = Double.NaN
        prevBnbNodes[arm] = 0.0
        prevLpSolves[arm] = 0.0
        cspFirstSolveGranted[arm] = false
        idleSharedUse[arm] = false
        lpEvidence[arm] = false
    }

    private fun isLpBoundingArm(arm: Int): Boolean =
        workers[arm].backtrackArm?.role == ArmRole.LpBounding || workers[arm].lpTree

    @Suppress("LongParameterList")
    private fun checkDeclined(
        arm: Int,
        claim: PortfolioClaim,
        stats: SolveStats,
        progress: PortfolioProgress,
        work: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): ArmRetirement? {
        if (!canRetireDeclined(arm, claim, work, failed, initializationCancelled, turnInterrupted)) return null
        val lp = stats.lp
        val admittedBlocks = lp.phases["COMPONENT_ADMISSION_NODE"]?.outcomes?.get("BLOCKS_SUM") ?: 0L
        val activeLp = hasNodeLpEffect(stats)
        if (activeLp) declinedSegments[arm] = 0
        val declined = !activeLp && admittedBlocks == 0L && !(lp.componentBlocks.max > 0.0) &&
            lp.componentSplits.sum == 0.0 && lp.nodePasses.sum > 0.0 && hasNonLpCompletePeer(arm)
        if (!declined) return null
        val noRootLpActivity = lp.rootPasses.sum == 0.0 && lp.rootPivots.sum == 0.0 &&
            lp.standalonePasses.sum == 0.0 && lp.componentPasses.sum == 0.0 && lp.rootBound.isNaN()
        declinedSegments[arm]++
        val threshold = if (noRootLpActivity || hasVacuousDeclinedRoot(arm, lp, progress)) {
            1
        } else {
            LP_DECLINED_POST_ROOT_SEGMENTS
        }
        return if (declinedSegments[arm] >= threshold) ArmRetirement(arm, "lp-declined") else null
    }

    private fun nodeTemplateDeclined(lp: LpStats): Boolean {
        val outcomes = lp.phases["TEMPLATE_PREPARATION_NODE"]?.outcomes ?: return false
        return (outcomes["DECLINED"] ?: 0L) > 0L && (outcomes["PREPARED"] ?: 0L) == 0L
    }

    private fun hasVacuousDeclinedRoot(arm: Int, lp: LpStats, progress: PortfolioProgress): Boolean =
        !lpEvidence[arm] && !idleSharedUse[arm] &&
            Signal.CutUses.name !in progress.credit && Signal.BoundUses.name !in progress.credit &&
            lp.rootReducedCostFixes.sum == 0.0 && lp.backjumps.sum == 0.0 &&
            (lp.rootBound.isNaN() || lp.rootBound <= 0.0) &&
            nodeTemplateDeclined(lp)

    private fun isVacuousPostRootLp(arm: Int, lp: LpStats): Boolean =
        !lpEvidence[arm] && lp.nodePasses.sum > 0.0 && lp.pruned.sum == 0.0 &&
            lp.fixed.sum == 0.0 && lp.rootReducedCostFixes.sum == 0.0 &&
            (lp.rootBound == 0.0 || nodeTemplateDeclined(lp))

    @Suppress("LongParameterList")
    private fun checkUnproductive(
        arm: Int,
        claim: PortfolioClaim,
        stats: SolveStats,
        progress: PortfolioProgress,
        charge: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): ArmRetirement? {
        val reserved = settings.minShares.getOrElse(arm) { 0.0 } > 0.0
        val lpProgressed = recordLpProgress(arm, claim, stats, progress)
        val bnbNodes = stats.search.nodes.sum
        val lpSolves = stats.lp.solves.sum
        // Before a first witness, an LP tree has no incumbent cutoff to prune by bound; keep its
        // pre-incumbent preference active while it continues completing nodes and node LP solves after
        // establishing LP evidence, and expire if either stops advancing.
        val activeBnbDive = workers[arm].lpTree && lpEvidence[arm] &&
            bnbNodes > prevBnbNodes[arm] && lpSolves > prevLpSolves[arm]
        prevBnbNodes[arm] = maxOf(prevBnbNodes[arm], bnbNodes)
        prevLpSolves[arm] = maxOf(prevLpSolves[arm], lpSolves)
        if (lpProgressed || activeBnbDive) {
            lpStaleSegments[arm] = 0
        } else if (!failed && !initializationCancelled && !turnInterrupted &&
            claim.fault == null && !claim.closedProof && charge > 0L
        ) {
            if (lpStaleSegments[arm] < Int.MAX_VALUE) lpStaleSegments[arm]++
        }
        val productive = lpProgressed ||
            (reserved && (lpEvidence[arm] || workers[arm].lpTree) && progress.ordinaryReward > 0.0)
        if (productive) {
            unproductiveSegments[arm] = 0
            return null
        }
        if (!canRetireUnproductive(arm, claim, charge, failed, initializationCancelled, turnInterrupted)) {
            return null
        }
        if (!hasNonLpCompletePeer(arm)) return null
        unproductiveSegments[arm]++
        val threshold = when {
            reserved && (workers[arm].lpTree || stats.lp.solves.sum == 0.0) -> LP_RESERVED_UNPRODUCTIVE_SEGMENTS
            !reserved && isVacuousPostRootLp(arm, stats.lp) -> LP_VACUOUS_UNPRODUCTIVE_SEGMENTS
            else -> LP_UNPRODUCTIVE_SEGMENTS
        }
        return if (!claim.initialProbe && unproductiveSegments[arm] >= threshold) {
            ArmRetirement(arm, "lp-unproductive")
        } else {
            null
        }
    }

    private fun recordLpProgress(
        arm: Int,
        claim: PortfolioClaim,
        stats: SolveStats,
        progress: PortfolioProgress,
    ): Boolean {
        val lp = stats.lp
        val scheduling = stats.scheduling
        // An LP tree records infeasibility and propagation refutations in `search.fails` without `lp.pruned`.
        val bnbPruned = if (workers[arm].lpTree) stats.search.fails.sum else 0.0
        val pruned = lp.pruned.sum + scheduling.lagrangianPruned.sum + scheduling.energeticPruned.sum + bnbPruned
        val fixed = lp.fixed.sum + lp.rootReducedCostFixes.sum
        val backjumps = lp.backjumps.sum
        val rootBound = lp.rootBound
        val prevBound = prevRootBound[arm]
        val rootBoundSet = rootBound.isFinite() && (!prevBound.isFinite() || rootBound > prevBound)
        val rootBoundImproved = prevBound.isFinite() && rootBound.isFinite() && rootBound > prevBound
        // An LP tree increments `lp.solves` before a pausable float LP starts, whereas `search.nodes` reflects
        // completed node evaluations after rollback on slice pauses.
        val firstSolveCompleted = if (workers[arm].lpTree) stats.search.nodes.sum > 0.0 else lp.solves.sum > 0.0
        val firstPivotingSolve = !cspFirstSolveGranted[arm] && !prevBound.isFinite() && !rootBound.isFinite() &&
            firstSolveCompleted && lp.pivots.sum > 0.0
        if (firstPivotingSolve) cspFirstSolveGranted[arm] = true
        val sharedUse = idleSharedUse[arm] ||
            Signal.CutUses.name in progress.credit || Signal.BoundUses.name in progress.credit
        idleSharedUse[arm] = false
        // In other CP-LP arms, CP propagation can raise Signal.Floor and CP search can find incumbents without
        // any LP deduction; require actual LP evidence (pruning, fixing, backjumps, bound improvement, or shared
        // cut/bound uses) before treating CP incumbent improvements as LP productivity. An LP tree is LP-driven.
        val floorProgress = Signal.Floor.name in progress.credit && workers[arm].lpTree
        val lpProgress = pruned > prevPruned[arm] || fixed > prevFixed[arm] || backjumps > prevBackjumps[arm] ||
            rootBoundImproved || floorProgress || sharedUse
        if (lpProgress) lpEvidence[arm] = true
        val incumbentProgress = (claim.improved || claim.acceptedIncumbents > 0L) &&
            (lpEvidence[arm] || workers[arm].lpTree)
        val productive = lpProgress || firstPivotingSolve || incumbentProgress || claim.closedProof
        prevPruned[arm] = maxOf(prevPruned[arm], pruned)
        prevFixed[arm] = maxOf(prevFixed[arm], fixed)
        prevBackjumps[arm] = maxOf(prevBackjumps[arm], backjumps)
        if (rootBoundSet) prevRootBound[arm] = rootBound
        return productive
    }

    @Suppress("LongParameterList")
    private fun canRetireDeclined(
        arm: Int,
        claim: PortfolioClaim,
        work: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): Boolean = !dedicated &&
        settings.minShares.getOrElse(arm) { 0.0 } == 0.0 &&
        !failed && !initializationCancelled && !turnInterrupted && claim.fault == null &&
        !claim.closedProof && !claim.improved && claim.acceptedIncumbents == 0L &&
        !claim.preparing && !(roster[arm].hasResumableSearch && roster[arm].preparationPending) &&
        work > 0L

    @Suppress("LongParameterList")
    private fun canRetireUnproductive(
        arm: Int,
        claim: PortfolioClaim,
        charge: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): Boolean = !dedicated &&
        settings.profile?.realColumns != true &&
        !failed && !initializationCancelled && !turnInterrupted && claim.fault == null &&
        !claim.closedProof &&
        charge > 0L

    private fun hasNodeLpEffect(stats: SolveStats): Boolean {
        val lp = stats.lp
        val scheduling = stats.scheduling
        return lp.solves.sum > 0.0 || lp.pivots.sum > 0.0 ||
            lp.pruned.sum > 0.0 || lp.fixed.sum > 0.0 || lp.cuts.sum > 0.0 ||
            scheduling.lagrangianPruned.sum > 0.0 || scheduling.energeticPruned.sum > 0.0
    }

    private fun hasNonLpCompletePeer(arm: Int): Boolean = workers.indices.any { other ->
        other != arm && !roster.retired(other) && !isStandbyInactive(other) &&
            workers[other].family == ArmFamily.Backtrack &&
            !workers[other].auxiliaryProof && !workers[other].improvementOnly && !workers[other].leads &&
            workers[other].permitsSourceProofs &&
            !isLpBoundingArm(other)
    }
}

// Single-core fast start and lazy cold-arm stagger: excludes seat 0's one-time preparation from its initial search
// window, keeps seat 0 running within its fast-start grace while closing or making rapid progress, and interleaves
// warm turns between successive cold-arm wakeups afterwards.
private class SingleCoreFastStart(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
    dedicated: Boolean,
) {
    private val workers = roster.workers
    val enabled: Boolean = !dedicated && settings.lanes == 1 && workers.size > 1
    private val prepLimitWork = scaledLimit(settings.slices.probeWork, FAST_START_PREPARATION_PROBES)
    private val prepLimitNanos = millisToNanos(
        minOf(settings.slices.baseMillis, scaledLimit(settings.slices.probeMillis, FAST_START_PREPARATION_PROBES)),
    )
    private val maxWork = scaledLimit(settings.slices.probeWork, FAST_START_GRACE_PROBES)
    private val maxNanos = millisToNanos(
        minOf(settings.slices.baseMillis, scaledLimit(settings.slices.probeMillis, FAST_START_GRACE_PROBES)),
    )
    private var leader = -1
    private var active = false
    private var done = !enabled
    private var prepNanos = 0L
    private var prepWork = 0L
    private var searchNanos = 0L
    private var searchWork = 0L
    private var searchLimitNanos = 0L
    private var searchLimitWork = 0L
    private var coldWakeupCooldown = 0
    private var staggerWorkSpent = 0L
    private var staggerNanosSpent = 0L
    private var warmedArms = 0

    fun activeArm(eligible: List<Int>): Int? {
        if (!active) return null
        val arm = leader
        if (arm < 0 || roster.retired(arm)) {
            finish()
            return null
        }
        return arm.takeIf { it in eligible && roster.free(it) }
    }

    fun allowColdWakeup(activeFastStart: Int?, coldCandidates: List<Int>, hasFreeWarm: Boolean): Boolean {
        if (!enabled) return true
        if (activeFastStart != null) return false
        val auxiliaryReady = coldCandidates.any { workers[it].auxiliaryProof } &&
            coldCandidates.none { !workers[it].auxiliaryProof && !workers[it].improvementOnly }
        return coldWakeupCooldown <= 0 || !hasFreeWarm || auxiliaryReady
    }

    fun begin(arm: Int): Boolean {
        if (!enabled || done || leader >= 0) return false
        val worker = workers[arm]
        if (worker.leads || worker.auxiliaryProof || worker.firstWitnessOnly) return false
        val ownShare = settings.minShares.getOrElse(arm) { 0.0 }
        val peerReserved = settings.minShares.indices.any { it != arm && settings.minShares[it] > 0.0 }
        if (peerReserved && ownShare == 0.0) {
            done = true
            return false
        }
        leader = arm
        active = true
        val baseProbes = if (worker.family.observable) 1 else FAST_START_COMPLETE_PROBES
        searchLimitWork = scaledLimit(settings.slices.probeWork, baseProbes)
        searchLimitNanos = millisToNanos(
            minOf(settings.slices.baseMillis, scaledLimit(settings.slices.probeMillis, baseProbes)),
        )
        return true
    }

    fun probeWorkCharged(claim: PortfolioClaim, charge: Long): Long {
        if (!active || claim.arm != leader) return charge
        if (claim.preparing) return 0L
        return (charge - claim.initializationWork.coerceAtLeast(0L)).coerceAtLeast(0L)
    }

    fun probeMillisCharged(claim: PortfolioClaim): Long {
        val totalNanos = claim.started.elapsedNow().inWholeNanoseconds.coerceAtLeast(0L)
        if (!active || claim.arm != leader) return totalNanos / NANOS_PER_MILLI
        if (claim.preparing) return 0L
        val openingPrepNanos = saturatedAdd(claim.materializationNanos, claim.initializationNanos).coerceAtLeast(0L)
        return (totalNanos - openingPrepNanos).coerceAtLeast(0L) / NANOS_PER_MILLI
    }

    fun remainingMillis(): Long {
        val remainingNanos = if (preparingBeforeSearch()) {
            (prepLimitNanos - prepNanos).coerceAtLeast(0L)
        } else {
            (searchLimitNanos - searchNanos).coerceAtLeast(0L)
        }
        return (saturatedAdd(remainingNanos, NANOS_PER_MILLI - 1L) / NANOS_PER_MILLI).coerceAtLeast(1L)
    }

    fun remainingWork(): Long = if (preparingBeforeSearch()) {
        (prepLimitWork - prepWork).coerceAtLeast(1L)
    } else {
        (searchLimitWork - searchWork).coerceAtLeast(1L)
    }

    @Suppress("LongParameterList")
    fun settle(
        claim: PortfolioClaim,
        progress: PortfolioProgress,
        work: Long,
        charge: Long,
        wasProbed: Boolean,
        isProbed: Boolean,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
        retiredNow: Boolean,
    ): Boolean {
        if (!enabled) return false
        val arm = claim.arm
        if (!wasProbed && isProbed) {
            warmedArms++
            if (active && arm != leader) finish()
        }
        val stopped = failed || initializationCancelled || claim.fault != null || retiredNow
        if (active && arm == leader) {
            settleLeader(claim, progress, work, charge, stopped || roster.retired(arm))
            val leaderFinished = !active && !isProbed
            if (leaderFinished) warmedArms++
            return leaderFinished
        }
        if (done) {
            val totalNanos = claim.started.elapsedNow().inWholeNanoseconds.coerceAtLeast(0L)
            settleStagger(arm, wasProbed, isProbed, turnInterrupted, stopped, charge, totalNanos)
        }
        return false
    }

    private fun settleLeader(
        claim: PortfolioClaim,
        progress: PortfolioProgress,
        work: Long,
        charge: Long,
        stopped: Boolean,
    ) {
        if (stopped) {
            finish()
            return
        }
        val totalNanos = claim.started.elapsedNow().inWholeNanoseconds.coerceAtLeast(0L)
        val progressed = hasProgress(claim, progress)
        val observablePaidWork = workers[claim.arm].family.observable && work > 0L
        if (claim.preparing && !observablePaidWork) {
            prepNanos = saturatedAdd(prepNanos, totalNanos)
            prepWork = saturatedAdd(prepWork, charge)
            if (progressed) extendLimits()
            val prepExceeded = prepWork >= prepLimitWork || (!settings.workScheduled && prepNanos >= prepLimitNanos)
            val firstPrepJustFinished = !claim.preparationPendingAfter && searchWork == 0L && searchNanos == 0L
            if (prepExceeded && !firstPrepJustFinished) finish()
            return
        }
        val openingPrepNanos = saturatedAdd(claim.materializationNanos, claim.initializationNanos).coerceAtLeast(0L)
        val openingPrepWork = claim.initializationWork.coerceAtLeast(0L)
        prepNanos = saturatedAdd(prepNanos, openingPrepNanos)
        prepWork = saturatedAdd(prepWork, openingPrepWork)
        searchNanos = saturatedAdd(searchNanos, (totalNanos - openingPrepNanos).coerceAtLeast(0L))
        searchWork = saturatedAdd(searchWork, ((if (work > 0L) work else charge) - openingPrepWork).coerceAtLeast(0L))
        if (progressed) extendLimits()
        if (searchWork >= searchLimitWork || (!settings.workScheduled && searchNanos >= searchLimitNanos)) finish()
    }

    @Suppress("LongParameterList")
    private fun settleStagger(
        arm: Int,
        wasProbed: Boolean,
        isProbed: Boolean,
        turnInterrupted: Boolean,
        stopped: Boolean,
        charge: Long,
        totalNanos: Long,
    ) {
        if (workers[arm].auxiliaryProof) return
        if (!wasProbed && isProbed) {
            if (warmedArms > 1) {
                coldWakeupCooldown = if (stopped) 0 else COLD_ARM_WAKEUP_STRIDE
                staggerWorkSpent = 0L
                staggerNanosSpent = 0L
            }
        } else if (wasProbed && coldWakeupCooldown > 0) {
            if (!turnInterrupted) {
                consumeStaggerTurn()
            } else {
                staggerWorkSpent = saturatedAdd(staggerWorkSpent, charge.coerceAtLeast(0L))
                if (!settings.workScheduled) staggerNanosSpent = saturatedAdd(staggerNanosSpent, totalNanos)
                val workSatisfied = staggerWorkSpent >= settings.slices.baseWork
                val timeSatisfied = !settings.workScheduled &&
                    staggerNanosSpent >= millisToNanos(settings.slices.baseMillis)
                if (workSatisfied || timeSatisfied) consumeStaggerTurn()
            }
        }
    }

    private fun consumeStaggerTurn() {
        coldWakeupCooldown = (coldWakeupCooldown - 1).coerceAtLeast(0)
        staggerWorkSpent = 0L
        staggerNanosSpent = 0L
    }

    private fun preparingBeforeSearch(): Boolean =
        roster[leader].preparationPending && searchNanos == 0L && searchWork == 0L

    private fun finish() {
        active = false
        done = true
        coldWakeupCooldown = 0
        staggerWorkSpent = 0L
        staggerNanosSpent = 0L
    }

    private fun hasProgress(claim: PortfolioClaim, progress: PortfolioProgress): Boolean {
        if (workers[claim.arm].family.observable) {
            val violation = progress.credit[Signal.Violation.name] ?: 0.0
            return Signal.Improvement.name in progress.credit || violation >= FAST_START_VIOLATION_PROGRESS
        }
        return claim.improved || claim.acceptedIncumbents > 0L ||
            Signal.Floor.name in progress.credit || Signal.RootFixings.name in progress.credit
    }

    private fun extendLimits() {
        val nextWork = saturatedAdd(searchWork, settings.slices.probeWork)
        searchLimitWork = maxOf(searchLimitWork, minOf(maxWork, nextWork))
        val nextNanos = saturatedAdd(searchNanos, millisToNanos(settings.slices.probeMillis))
        searchLimitNanos = maxOf(searchLimitNanos, minOf(maxNanos, nextNanos))
    }

    private fun scaledLimit(unit: Long, factor: Int): Long = unit.coerceAtMost(Long.MAX_VALUE / factor) * factor

    private fun millisToNanos(millis: Long): Long =
        millis.coerceAtMost(Long.MAX_VALUE / NANOS_PER_MILLI) * NANOS_PER_MILLI
}
