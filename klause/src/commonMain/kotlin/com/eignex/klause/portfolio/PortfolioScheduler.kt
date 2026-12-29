package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioProgress
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.PortfolioPhase
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.bandit.UnivariateBandit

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
    private val coverage = CoveragePolicy(roster, settings)
    private val continuations = ContinuationPolicy(roster, settings)
    private val trials = AuxiliaryTrialPolicy(workers.size, settings)
    private val rewards = RewardSettlement(roster, bandit, settings)
    private val ladder = SliceLadder(roster, settings)
    private val dedicated = settings.diagnostics == null && settings.lanes == workers.size &&
        workers.none { it.startAfterIncumbent || it.improvementOnly || it.auxiliaryProof }
    private val earlyCoreTrials = workers.indices.filter { workers[it].earlyCoreTrial }
    private val firstWitnessArms = workers.indices.filter { workers[it].firstWitnessOnly }
    private val probed = BooleanArray(workers.size)
    private val probeWorkLeft = LongArray(workers.size) { settings.slices.probeWork }
    private val probeMillisLeft = LongArray(workers.size) { settings.slices.probeMillis }
    private val declinedLpSegments = IntArray(workers.size)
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
    }

    fun reseedAllowed(arm: Int): Boolean = !roster.retired(arm) &&
        !(feasibilityComplete && workers[arm].firstWitnessOnly) && !(improving && trials.awaiting(arm))

    fun retirements(): List<ArmRetirement> {
        if (!feasibilityComplete || firstWitnessArms.isEmpty()) return emptyList()
        return firstWitnessArms.filter(roster::free).map { ArmRetirement(it, "first-witness") }
    }

    fun claim(lane: Int, turnCap: TurnCap? = null, available: ((Int) -> Boolean)? = null): PortfolioClaim? {
        if (workLimitReached) return null
        val admitted = coverage.eligibleArms(improving, feasibilityComplete)
        val runnable = if (available == null) admitted else admitted.filter(available)
        val dedicatedLane = dedicated && available == null
        val eligible = if (dedicatedLane) runnable else coverage.withinShare(runnable)
        val earlyCore = if (dedicatedLane) null else earlyCoreTrials.firstOrNull { it in eligible && roster.free(it) }
        val probe = if (dedicatedLane) null else eligible.filter { !probed[it] && roster.free(it) }
            .minByOrNull {
                val worker = workers[it]
                if (worker.auxiliaryProof) 2 else if (worker.leads && worker.advance == null) 0 else 1
            }
        val canRevisit = !dedicatedLane && !improving && earlyCore == null && probe == null
        val revisit = if (canRevisit && eligible.none { !probed[it] && !roster.retired(it) }) {
            continuations.revisit(eligible)
        } else null
        val priority = if (dedicatedLane) lane else earlyCore ?: probe
            ?: coverage.owedArm(eligible, improving)
            ?: coverage.owedCompleteArm(eligible, feasibilityComplete)
            ?: revisit
            ?: priorityPick(eligible)
        val reserve = if (priority == null) continuations.reserve(eligible, ladder.resumptionWork) else null
        val arm = priority ?: reserve?.takeIf { it.funded }?.arm ?: rewards.pick(eligible, coverage::workOf, ladder)
        if (arm < 0 || arm !in eligible || !roster.free(arm)) return null
        val revisiting = continuations.selected(arm, canRevisit)
        val initialProbe = !dedicatedLane && !probed[arm]
        val probing = initialProbe || (improving && trials.needsProbe(arm))
        return grant(arm, eligible, dedicatedLane, initialProbe, probing, revisiting, reserve, turnCap)
    }

    private fun priorityPick(eligible: List<Int>): Int? {
        val funded = coverage.fundedCore()
        if (funded != null && funded !in eligible) {
            eligible.filter { coverage.isCoreCoverageWorker(it) && roster.free(it) }
                .minByOrNull(coverage::workOf)?.let { return it }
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
        probing: Boolean,
        revisiting: Boolean,
        reserve: DecisionReserve?,
        turnCap: TurnCap?,
    ): PortfolioClaim {
        val fundedCoverage = coverage.fundedCore() != null && coverage.isCoreCoverageWorker(arm)
        val base = probing || revisiting || workers[arm].auxiliaryProof || fundedCoverage
        val continuingCore = workers[arm].auxiliaryProof && roster[arm].coreContinuationGrants > 0L
        val ordinary = ladder.workAllowance(base, continuingCore, reserve?.funded == true)
        val allowance = settings.diagnostics?.let { minOf(ordinary, it.workLimit - chargedWork) } ?: ordinary
        val time = ladder.timeAllowance(arm, base, continuingCore)
        val auxiliary = improving && trials.awaiting(arm)
        val baseTime = if (auxiliary) trials.capMillis(arm, roster[arm].preparationPending, time) else time
        val baseWork = if (auxiliary) trials.capWork(arm, allowance) else allowance
        val probeWork = if (initialProbe) minOf(baseWork, probeWorkLeft[arm].coerceAtLeast(1L)) else baseWork
        val probeTime = if (initialProbe && !settings.workScheduled) {
            minOf(baseTime, probeMillisLeft[arm].coerceAtLeast(1L))
        } else baseTime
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
        if (claim.closedProof) credit(arm, Signal.ProofClosure, 1.0)
        val charge = coverage.charge(claim, work, failed)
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
        coverage.observeLp(arm, stats?.lp, reward)
        val trial = trials.settle(claim, progress, charge)
        val ordinary = trial == TrialSettlement.Ordinary && !workers[arm].auxiliaryProof
        if (ordinary) rewards.update(claim, progress, paidWork, reward, initializationCancelled)
        if (ordinary && !claim.turnCapped && !turnInterrupted && !initializationCancelled) {
            ladder.observe(progress, if (improving) null else stats?.ls?.incumbentViolation)
        }
        rewards.settleIdle(claim, progress, phase) { idle ->
            publish(idle)
            if (idle.ordinaryReward > 0.0) trials.credit(idle.arm)
        }
        if (ordinary && !claim.probing && !claim.preparationRevisit && !claim.turnCapped && !turnInterrupted) {
            val activeArms = coverage.eligibleArms(improving, feasibilityComplete).count {
                !roster.retired(it) && !workers[it].auxiliaryProof
            }
            ladder.advance(minOf(settings.lanes, activeArms).coerceAtLeast(1))
        }
        val retirement = trial.trialExit?.let { ArmRetirement(arm, it) }
            ?: declinedLpRetirement(claim, stats, work, failed, initializationCancelled, turnInterrupted)
        return SegmentSettlement(reward, retirement)
    }

    @Suppress("LongParameterList")
    private fun declinedLpRetirement(
        claim: PortfolioClaim,
        stats: SolveStats?,
        work: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): ArmRetirement? {
        val arm = claim.arm
        if (!canRetireDeclinedLp(arm, claim, work, failed, initializationCancelled, turnInterrupted) || stats == null) {
            return null
        }
        val lp = stats.lp
        val admittedBlocks = lp.phases["COMPONENT_ADMISSION_NODE"]?.outcomes?.get("BLOCKS_SUM") ?: 0L
        val activeLp = hasNodeLpEffect(stats)
        if (activeLp) declinedLpSegments[arm] = 0
        val declined = !activeLp && admittedBlocks == 0L && !(lp.componentBlocks.max > 0.0) &&
            lp.componentSplits.sum == 0.0 && lp.nodePasses.sum > 0.0 && hasNonLpCompletePeer(arm)
        if (!declined) return null
        val noRootLpActivity = lp.rootPasses.sum == 0.0 && lp.rootPivots.sum == 0.0 &&
            lp.standalonePasses.sum == 0.0 && lp.componentPasses.sum == 0.0 && lp.rootBound.isNaN()
        declinedLpSegments[arm]++
        val threshold = if (noRootLpActivity) 1 else LP_DECLINED_POST_ROOT_SEGMENTS
        return if (declinedLpSegments[arm] >= threshold) ArmRetirement(arm, "lp-declined") else null
    }

    @Suppress("LongParameterList")
    private fun canRetireDeclinedLp(
        arm: Int,
        claim: PortfolioClaim,
        work: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ): Boolean = !dedicated &&
        workers[arm].backtrackArm == BacktrackArm.LpDefault &&
        settings.minShares.getOrElse(arm) { 0.0 } == 0.0 &&
        !failed && !initializationCancelled && !turnInterrupted && claim.fault == null &&
        !claim.closedProof && !claim.improved && claim.acceptedIncumbents == 0L &&
        !claim.preparing && !(roster[arm].hasResumableSearch && roster[arm].preparationPending) &&
        work > 0L

    private fun hasNodeLpEffect(stats: SolveStats): Boolean {
        val lp = stats.lp
        val scheduling = stats.scheduling
        return lp.solves.sum > 0.0 || lp.pivots.sum > 0.0 ||
            lp.pruned.sum > 0.0 || lp.fixed.sum > 0.0 || lp.cuts.sum > 0.0 ||
            scheduling.lagrangianPruned.sum > 0.0 || scheduling.energeticPruned.sum > 0.0
    }

    private fun hasNonLpCompletePeer(arm: Int): Boolean = workers.indices.any { other ->
        other != arm && !roster.retired(other) &&
            workers[other].family == ArmFamily.Backtrack &&
            !workers[other].auxiliaryProof && !workers[other].improvementOnly && !workers[other].leads &&
            workers[other].backtrackArm?.role != ArmRole.LpBounding
    }

    private fun settleInitialProbe(
        claim: PortfolioClaim,
        charge: Long,
        failed: Boolean,
        initializationCancelled: Boolean,
        turnInterrupted: Boolean,
    ) {
        val arm = claim.arm
        probeWorkLeft[arm] = (probeWorkLeft[arm] - charge).coerceAtLeast(0L)
        if (!settings.workScheduled) {
            val elapsedMs = claim.started.elapsedNow().inWholeMilliseconds.coerceAtLeast(0L)
            probeMillisLeft[arm] = (probeMillisLeft[arm] - elapsedMs).coerceAtLeast(0L)
        }
        val probeExhausted = probeWorkLeft[arm] <= 0L ||
            (!settings.workScheduled && probeMillisLeft[arm] <= 0L)
        if (!turnInterrupted || failed || initializationCancelled || probeExhausted) {
            probed[arm] = true
        }
    }

    fun foldedLp(lp: LpStats): LpStats = continuations.folded(lp)

    val ledger get() = rewards.ledger
    val proofLedger get() = rewards.proofLedger ?: rewards.ledger
}
