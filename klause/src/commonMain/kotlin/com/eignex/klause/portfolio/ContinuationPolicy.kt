package com.eignex.klause.portfolio

import com.eignex.klause.stats.LpPhaseStats
import com.eignex.klause.stats.LpStats
import kotlin.math.ceil

internal class ContinuationPolicy(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
) {
    private val workers = roster.workers
    private val continuationBudget = settings.continuationBudget
    private val preparationRevisits = BooleanArray(workers.size)
    private var continuingPreparation = -1
    private var nextPreparationArm = 0
    private var numericalContinuationArm: Int? = null
    private var numericalContinuationEligibleAt = Long.MAX_VALUE
    private var numericalContinuationQueued = false
    private var numericalContinuationOffered = false
    private var numericalContinuationSatisfiedOrdinarily = false
    private var decisionContinuation: DecisionContinuation? = null
    private var improvingProbe: Int? = null

    fun continuePreparation(arm: Int) {
        continuingPreparation = arm
    }

    fun revisitPreparation(arm: Int) {
        preparationRevisits[arm] = true
    }

    fun revisit(eligible: List<Int>): Int? =
        eligible.filter { preparationRevisits[it] && roster.free(it) }
            .minByOrNull { (it - nextPreparationArm + workers.size) % workers.size }

    fun priority(eligible: List<Int>, segmentIndex: Long): Int? {
        val preparing = continuingPreparation
        if (preparing >= 0 && !roster.busy(preparing)) {
            if (!roster.retired(preparing) && preparing in eligible && roster[preparing].canContinuePreparation) {
                return preparing
            }
            continuingPreparation = -1
        }
        val continuation = numericalContinuationArm
        if (continuation != null && segmentIndex >= numericalContinuationEligibleAt &&
            continuation in eligible && roster.free(continuation)
        ) {
            numericalContinuationOffered = true
            return continuation
        }
        return null
    }

    fun selected(arm: Int, canRevisit: Boolean): Boolean {
        releaseDecisions(arm)
        if (arm == numericalContinuationArm) {
            numericalContinuationArm = null
            numericalContinuationSatisfiedOrdinarily = !numericalContinuationOffered
        }
        if (!canRevisit || !preparationRevisits[arm]) return false
        preparationRevisits[arm] = false
        nextPreparationArm = (arm + 1) % workers.size
        return true
    }

    fun recordNumericalChoice(claim: PortfolioClaim) {
        if (numericalContinuationQueued || settings.diagnostics != null ||
            workers[claim.arm].backtrackArm != BacktrackArm.LpDefault
        ) return
        numericalContinuationQueued = true
        numericalContinuationArm = claim.arm
        // Give peers a chance to consume the slice's shared evidence.
        numericalContinuationEligibleAt = claim.segment + 2
    }

    fun folded(lp: LpStats): LpStats = if (!numericalContinuationQueued) lp else lp.withPhases(
        phases = lp.phases + ("BRANCH_CONTINUATION_NODE" to LpPhaseStats(outcomes = mapOf(
            "QUEUED" to 1L, "OFFERED" to if (numericalContinuationOffered) 1L else 0L,
            "SATISFIED_ORDINARILY" to if (numericalContinuationSatisfiedOrdinarily) 1L else 0L,
        ))),
    )

    private fun eligibleImprovingProbe(claim: PortfolioClaim): Boolean {
        val worker = workers[claim.arm]
        return settings.lanes == 1 && claim.initialProbe && claim.fault == null &&
            worker.family == ArmFamily.Backtrack && worker.permitsSourceProofs &&
            !worker.auxiliaryProof && !worker.improvementOnly &&
            (!claim.hadIncumbent || !worker.restartingSearch)
    }

    fun recordAcceptedImprovement(claim: PortfolioClaim) {
        // A complete-search probe that establishes or beats an incumbent has a promising retained tree.
        // A newer improvement supersedes its cutoff and cancels its turn.
        improvingProbe = claim.arm.takeIf { eligibleImprovingProbe(claim) }
        val budget = continuationBudget ?: return
        decisionContinuation = null
        claim.continuationCeiling = (budget.decisionsLeft() * (1.0 - IMPROVEMENT_PROOF_SHARE)).toLong()
    }

    // A decision-heavy productive slice estimates the next turn's decision demand. Reserve
    // only discretionary decisions, after the retained proof share, and only for the same handle.
    fun recordDecisionContinuation(claim: PortfolioClaim, work: Long) {
        if (claim.fault != null) {
            if (improvingProbe == claim.arm) improvingProbe = null
            return
        }
        if (claim.foundFirst) improvingProbe = claim.arm.takeIf { eligibleImprovingProbe(claim) }
        val worker = workers[claim.arm]
        if (claim.continuationCeiling <= 0L || work <= 0L ||
            worker.family != ArmFamily.Backtrack || worker.auxiliaryProof ||
            !roster[claim.arm].canResumeDecisions
        ) return
        val decisions = checkNotNull(continuationBudget).spent - claim.decisionStart
        if (decisions <= work - decisions) return
        decisionContinuation = DecisionContinuation(claim.arm, claim.continuationCeiling,
            decisions.toDouble() / work)
    }

    // Closing a handle also cancels its reservation, including before a reseed of the same arm.
    fun releaseDecisions(arm: Int) {
        if (improvingProbe == arm) improvingProbe = null
        if (decisionContinuation?.arm == arm) decisionContinuation = null
    }

    fun reserve(eligible: List<Int>, resumptionWork: Long): DecisionReserve? {
        // Give the retained tree a resumption slice after required coverage. It runs immediately,
        // so no decisions need to be held back from another worker.
        val probe = improvingProbe
        if (probe != null && probe in eligible && roster.free(probe) && roster[probe].hasResumableSearch) {
            return DecisionReserve(probe, demand = 0L, funded = true)
        }
        val continuation = decisionContinuation ?: return null
        if (continuation.arm !in eligible || !roster.free(continuation.arm)) return null
        val demand = minOf(continuation.ceiling, ceil(resumptionWork * continuation.decisionsPerWork).toLong())
        return DecisionReserve(continuation.arm, demand, checkNotNull(continuationBudget).decisionsLeft() <= demand)
    }

    private class DecisionContinuation(val arm: Int, val ceiling: Long, val decisionsPerWork: Double)
}

internal class DecisionReserve(val arm: Int, val demand: Long, val funded: Boolean)
