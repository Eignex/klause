package com.eignex.klause.portfolio

import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds

internal class AuxiliaryTrialPolicy(size: Int, settings: SchedulerSettings) {
    private val incumbentProbeArms = settings.incumbentProbeArms
    private val workScheduled = settings.workScheduled
    private val productive = BooleanArray(size)
    private val trialStarted = BooleanArray(size)

    // Auxiliary incumbent trials must be able to complete private setup without exhausting
    // their separate bounded search evaluation or growing the ordinary slice ladder.
    private val trialPreparationTime = Array(size) { Duration.ZERO }
    private val preparationTimeLimit = settings.slices.baseMillis.milliseconds * AUXILIARY_PREPARATION_ALLOWANCES
    private val trialSearchWork = LongArray(size)
    private val trialPreparationWork = LongArray(size)
    private val trialSearchTime = Array(size) { Duration.ZERO }
    private val trialTimeLimit = settings.slices.baseMillis.milliseconds * AUXILIARY_SEARCH_TIME_ALLOWANCES
    private val trialWorkLimit = settings.slices.maxWork
        .coerceAtMost(Long.MAX_VALUE / AUXILIARY_SEARCH_WORK_ALLOWANCES) * AUXILIARY_SEARCH_WORK_ALLOWANCES

    fun awaiting(arm: Int): Boolean = arm in incumbentProbeArms && !productive[arm]

    fun needsProbe(arm: Int): Boolean = awaiting(arm) && !trialStarted[arm]

    fun pending(arm: Int): Boolean = awaiting(arm) && trialStarted[arm]

    fun capMillis(arm: Int, preparing: Boolean, time: Long): Long {
        val remaining = if (preparing) preparationTimeLimit - trialPreparationTime[arm]
        else trialTimeLimit - trialSearchTime[arm]
        return minOf(time, remaining.inWholeMilliseconds.coerceAtLeast(1L))
    }

    fun capWork(arm: Int, allowance: Long): Long = minOf(allowance, trialWorkLimit - trialSearchWork[arm])

    fun credit(arm: Int) {
        productive[arm] = true
    }

    fun settle(claim: PortfolioClaim, progress: PortfolioProgress, charge: Long): TrialSettlement {
        val arm = claim.arm
        val paid = !progress.failed && claim.fault == null
        if ((paid && progress.ordinaryReward > 0.0) || claim.improved) credit(arm)
        if (!claim.hadIncumbent || !awaiting(arm) || !paid) return TrialSettlement.Ordinary
        trialStarted[arm] = true
        if (claim.preparing) {
            trialPreparationTime[arm] += claim.trialTime
            trialPreparationWork[arm] += minOf(charge, trialWorkLimit - trialPreparationWork[arm])
        } else {
            trialSearchTime[arm] += claim.trialTime
            val trialWork = if (workScheduled) charge else progress.work
            if (trialWork > 0L) trialSearchWork[arm] += minOf(trialWork, trialWorkLimit - trialSearchWork[arm])
        }
        return when {
            trialSearchWork[arm] >= trialWorkLimit -> TrialSettlement.SearchWork
            workScheduled && trialPreparationWork[arm] >= trialWorkLimit -> TrialSettlement.PreparationWork
            !workScheduled && trialSearchTime[arm] >= trialTimeLimit -> TrialSettlement.SearchTime
            !workScheduled && trialPreparationTime[arm] >= preparationTimeLimit -> TrialSettlement.PreparationTime
            else -> TrialSettlement.Pending
        }
    }
}

internal enum class TrialSettlement(val trialExit: String? = null) {
    Ordinary,
    Pending,
    SearchWork("trial-search-work"),
    PreparationWork("trial-preparation-work"),
    SearchTime("trial-search-time"),
    PreparationTime("trial-preparation-time"),
}

private const val AUXILIARY_SEARCH_WORK_ALLOWANCES = 12
private const val AUXILIARY_SEARCH_TIME_ALLOWANCES = 4
private const val AUXILIARY_PREPARATION_ALLOWANCES = 12
