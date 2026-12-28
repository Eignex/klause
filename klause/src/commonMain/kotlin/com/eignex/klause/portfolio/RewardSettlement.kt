package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.PortfolioProgress
import com.eignex.klause.stats.PortfolioPhase
import com.eignex.klause.stats.SolveStats
import com.eignex.kumulant.bandit.UnivariateBandit

internal class RewardSettlement(
    private val roster: SchedulingRoster,
    private val bandit: UnivariateBandit,
    settings: SchedulerSettings,
) {
    private val workers = roster.workers
    private val diagnostics = settings.diagnostics
    private val phaseRetention = settings.phaseRetention
    private val recorded = BooleanArray(workers.size)
    var improving = false
        private set
    private val families = FamilyPolicy(bandit.random, settings.profile?.let(FamilyPrior::of) ?: FamilyPrior.UNIFORM)
    private val earnable = workers.map { it.signals }
    val ledger = RewardLedger(workers.size) { arm, signal ->
        !workers[arm].auxiliaryProof && signal in earnable[arm]
    }
    val proofLedger = if (workers.any { it.auxiliaryProof }) {
        RewardLedger(workers.size) { arm, signal -> workers[arm].auxiliaryProof && signal in earnable[arm] }
    } else null

    fun ledgerFor(arm: Int): RewardLedger = if (workers[arm].auxiliaryProof) checkNotNull(proofLedger) else ledger
    private val proofProgress = proofLedger?.let { ProgressCredit(workers.size) }
    private val progress = ProgressCredit(workers.size)

    fun startImprovementPhase() {
        improving = true
        ledger.resetPhase()
        proofLedger?.resetPhase()
        for (arm in workers.indices) {
            ledger.suppress(arm, Signal.Violation)
            proofLedger?.suppress(arm, Signal.Violation)
        }
        (bandit as? DiscountedThompson)?.fade(phaseRetention)
        families.fade(phaseRetention)
    }

    fun pick(eligibleArms: List<Int>, workOf: (Int) -> Double): Int {
        val free = eligibleArms.filter(roster::free)
        if (free.isEmpty()) return -1
        val present = free.mapTo(LinkedHashSet()) { policyFamily(it) }
        val eligible = if (improving) present else present.filter { it != ArmFamily.Lns }.ifEmpty { present }
        val family = families.choose(eligible)
        val candidates = free.filter { policyFamily(it) == family }
        // Complete-search progress can remain invisible until a leaf; shared deductions do not
        // establish which search will reach the first witness.
        if (!improving && !family.observable) return candidates.minBy(workOf)
        return armAmong(candidates)
    }

    private fun policyFamily(arm: Int): ArmFamily {
        val family = workers[arm].family
        return if (!improving && family == ArmFamily.Lns &&
            roster[arm].bootstrapPending
        ) {
            ArmFamily.LocalSearch
        } else {
            family
        }
    }

    // A policy that cannot be restricted to candidates is asked until it names one of them.
    private fun armAmong(candidates: List<Int>): Int {
        (bandit as? DiscountedThompson)?.let { return it.chooseAmong(candidates) }
        repeat(workers.size) {
            val chosen = bandit.choose()
            if (chosen in candidates) return chosen
        }
        return candidates.first()
    }

    fun observe(arm: Int, newSearch: Boolean, stats: SolveStats?) {
        val observer = if (workers[arm].auxiliaryProof) checkNotNull(proofProgress) else progress
        if (newSearch) observer.startSearch(arm)
        if (stats != null) observer.observe(ledgerFor(arm), arm, stats, creditViolation = !improving)
    }

    fun settle(claim: PortfolioClaim, work: Long, paidWork: Long, failed: Boolean): PortfolioProgress {
        val arm = claim.arm
        val account = ledgerFor(arm)
        val credit = account.pendingCreditOf(arm)
        val earned = account.settle(arm, paidWork)
        val settled = PortfolioProgress(arm,
            if (claim.closedProof) PortfolioPhase.PROOF_CLOSURE else claim.selectedPhase,
            work, claim.started.elapsedNow().inWholeNanoseconds, claim.verificationWork,
            claim.improved, failed, credit, earned,
            acceptedIncumbents = claim.acceptedIncumbents, refuted = claim.fault != null,
            checkingNanos = claim.checkingNanos, initializationNanos = claim.initializationNanos,
            initializationWork = claim.initializationWork,
            constructionNanos = if (!recorded[arm]) workers[arm].constructionNanos else 0,
            preparing = claim.preparing)
        recorded[arm] = true
        return settled
    }

    fun rewardFor(progress: PortfolioProgress): Double =
        if (progress.failed || progress.refuted) 0.0 else progress.ordinaryReward.also {
            require(it.isFinite() && it in 0.0..1.0) { "portfolio reward must be finite and in [0, 1]" }
        }

    fun update(
        claim: PortfolioClaim,
        progress: PortfolioProgress,
        paidWork: Long,
        reward: Double,
        initializationCancelled: Boolean,
    ) {
        val arm = claim.arm
        val denom = claim.fullSliceWork.coerceAtLeast(1L)
        // One segment contributes at most one full-slice observation; an uninterruptible step that overshoots its
        // work allowance must not wipe peer history via exponential decay or bury this arm in failures.
        val boundedWork = if (progress.failed) denom else paidWork.coerceIn(0L, denom)
        updateArm(arm, reward, boundedWork.toDouble() / denom)
        val family = policyFamily(arm)
        val unstartedObservable = family.observable && (claim.preparing || initializationCancelled)
        if (!unstartedObservable && (reward > 0.0 || !claim.turnCapped || paidWork >= denom)) {
            families.record(
                family,
                progressed = reward > 0.0,
                plateau = improving,
                reward = if (family.observable) reward else null,
            )
        }
    }

    private fun updateArm(arm: Int, reward: Double, weight: Double) {
        bandit.update(arm, reward, weight)
        diagnostics?.onEvent?.invoke(PortfolioEvent.Rewarded(arm, reward, weight))
    }

    fun settleIdle(claim: PortfolioClaim, phase: PortfolioPhase, publish: (PortfolioProgress) -> Unit) {
        // Pay out credit from peers using what an idle arm shared, even if it is never picked again.
        for (other in workers.indices) {
            val account = ledgerFor(other)
            if (other == claim.arm || !roster.free(other) || !account.hasPending(other)) continue
            val progress = PortfolioProgress(other, phase,
                0, 0, 0, false, false, account.pendingCreditOf(other), account.settleIdle(other, claim.sliceWork),
                idleCredit = true)
            publish(progress)
            val reward = rewardFor(progress)
            if (!workers[other].auxiliaryProof) updateArm(other, reward, 1.0)
        }
    }
}
