package com.eignex.klause.portfolio

import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeMark

internal class CoveragePolicy(
    private val roster: SchedulingRoster,
    private val settings: SchedulerSettings,
) {
    private val workers = roster.workers
    private val workScheduled = settings.workScheduled
    private val baseSliceWork = settings.slices.baseWork
    private val minShares = settings.minShares
    private val improvementProofShare = settings.improvementProofShare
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
    private var cutoffElapsed: DoubleArray? = null

    private val reservedBudget = settings.continuationBudget.takeIf {
        settings.reserveByNodeBudget && minShares.isNotEmpty()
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
        settings.diagnostics?.onEvent?.invoke(
            PortfolioEvent.Charged(claim.segment, arm, work, checking, charge, failed),
        )
        return charge
    }

    fun incumbentImproved(cutoffChanged: Boolean = true) {
        val elapsed = DoubleArray(workers.size) { elapsedNanos(it) }
        incumbentElapsed = elapsed
        if (cutoffChanged || cutoffElapsed == null) cutoffElapsed = elapsed
    }

    private fun elapsedNanos(arm: Int): Double =
        if (workScheduled) armWork[arm] else
            armNanos[arm].toDouble() + (activeSince[arm]?.elapsedNow()?.inWholeNanoseconds ?: 0L)

    fun fundedCore(): Int? = if (settings.lanes != 1 || workScheduled) null else workers.indices.firstOrNull {
        !roster.retired(it) && workers[it].auxiliaryProof &&
            roster[it].coreContinuationGrants > 0L
    }

    fun isCoreCoverageWorker(arm: Int): Boolean = workers[arm].family == ArmFamily.Backtrack &&
        !workers[arm].auxiliaryProof && !workers[arm].improvementOnly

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
        } else complete.all { roster.retired(it) || siblingWork[it] >= baseSliceWork }
        val earlyCovered = complete.all { roster.retired(it) || initialCoreCoverage[it] >= baseSliceWork }
        return if (covered) eligible else eligible.filter {
            !workers[it].auxiliaryProof || (earlyCovered &&
                (workers[it].earlyCoreTrial || (!proofStarted && workers[it].retainInitialProofCoverage)))
        }
    }

    fun owedArm(eligibleArms: List<Int>, improving: Boolean): Int? {
        if (minShares.isEmpty() || (improving && settings.reserveBeforeIncumbentOnly)) return null
        var owed: Int? = null
        var deficit = 0.0
        for (arm in eligibleArms) {
            if (!roster.free(arm)) continue
            val share = minShares[arm]
            val short = when {
                workScheduled -> share * chargedWork - armWork[arm]
                armNodeCharges != null -> share * totalNodeCharges - armNodeCharges[arm]
                else -> share * totalNanos - armNanos[arm]
            }
            if (short > deficit) {
                owed = arm
                deficit = short
            }
        }
        return owed
    }

    fun owedCompleteArm(eligibleArms: List<Int>, feasibilityComplete: Boolean): Int? {
        if (feasibilityComplete) return null
        val active = eligibleArms.filter { !roster.retired(it) && !workers[it].auxiliaryProof }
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
        val active = eligibleArms.filter { !roster.retired(it) && !workers[it].auxiliaryProof }
        val complete = active.filter {
            val worker = workers[it]
            worker.family == ArmFamily.Backtrack && !worker.restartingSearch &&
                !worker.improvementOnly && worker.permitsSourceProofs && roster[it].hasResumableSearch &&
                !awaitingTrial(it)
        }
        val free = complete.filter { !roster.busy(it) }
        if (free.isEmpty()) return null
        val elapsed = active.associateWith { (elapsedNanos(it) - baseline[it]).coerceAtLeast(0.0) }
        val total = elapsed.values.sum()
        val cutoffBaseline = cutoffElapsed ?: baseline
        if (cutoffBaseline === baseline) {
            val owed = total * improvementProofShare / complete.size
            return free.minBy { elapsed.getValue(it) }.takeIf { elapsed.getValue(it) < owed }
        }
        val cutoffTime = active.associateWith {
            (elapsedNanos(it) - cutoffBaseline[it]).coerceAtLeast(0.0)
        }
        val cutoffTotal = cutoffTime.values.sum()
        // Retained exhaustive traversal can close a proof without earning a progress signal.
        // Fund it throughout the incumbent epoch so a long competing segment cannot consume its catch-up time.
        val debt = free.associateWith { arm ->
            val boundOnly = workers[arm].canonicalIncumbentIsCutoff
            val available = if (boundOnly) cutoffTotal else total
            val spent = (if (boundOnly) cutoffTime else elapsed).getValue(arm)
            available * improvementProofShare / complete.size - spent
        }
        return free.maxBy { debt.getValue(it) }.takeIf { debt.getValue(it) > 0.0 }
    }
}
