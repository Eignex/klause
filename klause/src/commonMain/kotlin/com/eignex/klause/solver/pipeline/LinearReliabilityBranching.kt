package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpDirectionalSamples
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpProbeDecline
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.lp.optimization.LinearCheckedSplit
import com.eignex.klause.lp.optimization.floorSplit
import com.eignex.klause.lp.optimization.modeledAllocation
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo

internal enum class SourceReliabilityBranching { Automatic, SourceOrder, Withheld }

internal class LinearReliabilityBranching(
    private val source: SourceScope,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    internal class Parent(val coordinate: SourceCoordinate, val value: BigFraction, val fraction: Double)

    private class Direction {
        val gain = LpDirectionalSamples()
        val work = LpDirectionalSamples()
    }

    private class History {
        val down = Direction()
        val up = Direction()
    }

    private class Forecast(
        val floor: Double, val ceiling: Double, val rateFloor: Double? = null, val rateCeiling: Double? = null,
    ) {
        private fun floorAgainst(other: Forecast): Double = if (other.rateFloor != null) rateFloor ?: floor else floor
        private fun ceilingAgainst(other: Forecast): Double =
            if (other.rateFloor != null) rateCeiling ?: ceiling else ceiling

        fun preferredTo(other: Forecast?, baseline: Forecast): Boolean {
            if (other == null) return true
            val separated = separatedFrom(baseline)
            if (separated != other.separatedFrom(baseline)) return separated
            return floorAgainst(other) > other.floorAgainst(this)
        }

        fun separatedFrom(other: Forecast): Boolean = floorAgainst(other) > other.ceilingAgainst(this)
    }

    private val history = MutableIntObjectMap<History>()
    private var stamp = 0L
    private var probeWork = 0L
    private var probes = 0
    private val attemptedCutoffColumns = IntArray(MAX_CUTOFF_PROBES) { -1 }
    private var acceptedCutoff = false

    class CheckedChoice(val candidate: Pair<SourceCoordinate, BigFraction>, val split: LinearCheckedSplit)

    fun beginObservation() {
        if (stamp < Long.MAX_VALUE) stamp++
    }

    fun parent(
        candidate: Pair<SourceCoordinate, BigFraction>, bound: SourceEvidence?, condition: SourceCondition,
    ): Parent? {
        val value = boundValue(bound, condition) ?: return null
        if (!pay(8L, 64L)) return null
        val fraction = fraction(candidate)
        if (!validFraction(fraction)) return null
        return Parent(candidate.first, value, fraction)
    }

    fun observeChild(
        parent: Parent, upper: Boolean, bound: SourceEvidence?, condition: SourceCondition, work: Long,
    ) {
        val child = boundValue(bound, condition) ?: return
        if (!pay(8L)) return
        val minimizes = source.objective?.sense == ObjectiveSense.MINIMIZE
        val delta = if (minimizes) child - parent.value else parent.value - child
        val gain = delta.toDouble() / if (upper) parent.fraction else 1.0 - parent.fraction
        if (!gain.isFinite() || gain < 0.0) return
        val entry = history[parent.coordinate.id] ?: run {
            if (!pay(8L, 512L)) return
            History().also { history.put(parent.coordinate.id, it) }
        }
        val direction = if (upper) entry.down else entry.up
        direction.gain.expire(stamp, HISTORY_AGE)
        direction.gain.add(gain, stamp)
        direction.work.expire(stamp, HISTORY_AGE)
        direction.work.add(maxOf(1L, work).toDouble(), stamp)
        observe(if (upper) "BoundDown" else "BoundUp", 1L)
    }

    fun recommend(candidates: List<Pair<SourceCoordinate, BigFraction>>): Pair<SourceCoordinate, BigFraction>? {
        if (candidates.size < 2 || !pay(8L)) return null
        val first = candidates.first()
        val firstFraction = fraction(first)
        if (!validFraction(firstFraction)) return null
        val baseline = prediction(first.first, firstFraction) ?: return null
        var best: Pair<SourceCoordinate, BigFraction>? = null
        var bestForecast: Forecast? = null
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val fraction = fraction(candidate)
            if (!validFraction(fraction)) continue
            val forecast = prediction(candidate.first, fraction) ?: continue
            if (forecast.preferredTo(bestForecast, baseline)) {
                best = candidate
                bestForecast = forecast
            }
        }
        if (bestForecast?.separatedFrom(baseline) != true || !pay(1L, 64L)) return null
        observe("RecommendationsFromHistory", 1L)
        return best
    }

    fun probe(
        candidates: List<Pair<SourceCoordinate, BigFraction>>, bound: SourceEvidence, condition: SourceCondition,
        incumbent: () -> BigFraction?,
        measure: (Pair<SourceCoordinate, BigFraction>, Long, Double, (LpProbeMetrics) -> Unit) -> LinearCheckedSplit?,
    ): CheckedChoice? {
        if (probes >= MAX_CUTOFF_PROBES || candidates.size < 2 || stop() || acceptedCutoff) return null
        val offered = cutoffAllowance()
        if (offered < MIN_SCOPED_WORK) return null
        val reference = boundValue(bound, condition) ?: return null
        val cutoff = incumbent() ?: return null
        val minimizes = source.objective?.sense == ObjectiveSense.MINIMIZE
        val difference = if (minimizes) cutoff - reference else reference - cutoff
        val minimumGain = difference.toDouble()
        if (!minimumGain.isFinite() || minimumGain <= 0.0) return null
        var challenger = cutoffCandidate(candidates) ?: return null
        val first = candidates.first()
        val firstFraction = fraction(first)
        if (!validFraction(firstFraction)) return null
        val baseline = prediction(first.first, firstFraction)
        val batchOverhead = 8L
        var zeroLogicalGain = false
        fun checkCandidate(allowance: Long): LinearCheckedSplit? {
            if (!pay(batchOverhead)) return null
            attemptedCutoffColumns[probes] = challenger.first.id
            probes++
            observe("ProbeBatches", 1L)
            observe("ProbeCandidate@" + challenger.first.id, 1L)
            val before = funding.spent
            return try {
                measure(challenger, allowance, minimumGain) { metrics ->
                    if (metrics.decline == LpProbeDecline.ZERO_LOGICAL_GAIN) zeroLogicalGain = true
                    recordProbe(metrics)
                }
            } finally {
                val work = funding.spent - before
                probeWork += work
                observe("ProbeChargedWork", work)
            }
        }
        val start = funding.spent
        val pair = checkCandidate(offered) ?: run {
            if (!zeroLogicalGain || probes >= MAX_CUTOFF_PROBES || stop()) return null
            challenger = cutoffCandidate(candidates) ?: return null
            val remaining = minOf(cutoffAllowance(), offered - (funding.spent - start) - batchOverhead)
            if (remaining < MIN_SCOPED_WORK) return null
            observe("ProbeLogicalAlternateOffers", 1L)
            checkCandidate(remaining)
        } ?: return null
        val threshold = challenger.floorSplit().second
        val below = boundValue(pair.below, condition.bound(challenger.first, threshold, upper = true),
            matchingCondition = true) ?: return null
        val above = boundValue(pair.above,
            condition.bound(challenger.first, threshold + BigFraction.ONE, upper = false),
            matchingCondition = true) ?: return null
        observe("ProbeCheckedSourcePairs", 1L)
        val downGain = (if (minimizes) below - reference else reference - below).toDouble()
        val upGain = (if (minimizes) above - reference else reference - above).toDouble()
        if (!downGain.isFinite() || !upGain.isFinite() || minOf(downGain, upGain) <= 0.0 || stop()) return null
        val reachesCutoff = if (minimizes) below >= cutoff || above >= cutoff
        else below <= cutoff || above <= cutoff
        if (!reachesCutoff) return null
        observe("ProbeCheckedCutoffPair", 1L)
        if (baseline != null && score(downGain, upGain) <= baseline.ceiling) return null
        acceptedCutoff = true
        observe("RecommendationsFromProbe", 1L)
        return CheckedChoice(challenger, pair)
    }

    private fun cutoffAllowance(): Long = minOf(
        MAX_PROBE_WORK, funding.availableWork / 8L, funding.remainingAllocation / 64L,
        (funding.spent - probeWork) / 32L - probeWork,
    )

    private fun cutoffCandidate(
        candidates: List<Pair<SourceCoordinate, BigFraction>>,
    ): Pair<SourceCoordinate, BigFraction>? {
        var best: Pair<SourceCoordinate, BigFraction>? = null
        var bestBalance = 0.0
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(4L)) return null
            val candidate = candidates[index]
            if (candidate.first.id in attemptedCutoffColumns) continue
            val fraction = fraction(candidate)
            if (!validFraction(fraction) || prediction(candidate.first, fraction) != null) continue
            val balance = minOf(fraction, 1.0 - fraction)
            if (balance > bestBalance) {
                bestBalance = balance
                best = candidate
            }
        }
        return best
    }

    private fun recordProbe(metrics: LpProbeMetrics) {
        observe("ProbeChildren", metrics.completed.toLong())
        observe("ProbeCertificateWork", metrics.certificateWork)
        observe("ProbeCertificateBasisWork", metrics.certificateBasisWork)
        observe("ProbeCertificateRestarts", metrics.certificateRestarts.toLong())
        observe("ProbePreparationWork", metrics.preparationWork)
        observe("ProbeAllocation", metrics.modeledAllocation)
        metrics.decline?.let { observe("ProbeDeclined" + it.name, 1L) }
    }

    private fun boundValue(
        evidence: SourceEvidence?, condition: SourceCondition, matchingCondition: Boolean = false,
    ): BigFraction? {
        if (evidence == null || evidence.scope.revision != source.revision ||
            evidence.scope.objective != source.objective ||
            (if (matchingCondition) evidence.scope.condition != condition else evidence.scope.condition !== condition)
        ) return null
        return ((evidence.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
    }

    private fun pay(work: Long, bytes: Long = 0L): Boolean {
        if (stop() || work >= funding.availableWork || bytes > funding.remainingAllocation / 8L) return false
        if (bytes > 0L && !funding.reserveAllocation(bytes)) return false
        budget.observe(preparation = work)
        observe("PolicyWork", work)
        return true
    }

    private fun prediction(coordinate: SourceCoordinate, fraction: Double): Forecast? {
        val entry = history[coordinate.id] ?: return null
        val down = entry.down.gain
        val up = entry.up.gain
        down.expire(stamp, HISTORY_AGE)
        if (!down.stable) return null
        up.expire(stamp, HISTORY_AGE)
        if (!up.stable) return null
        val downFloor = down.gain * fraction
        val downCeiling = down.ceiling * fraction
        val upFloor = up.gain * (1.0 - fraction)
        val upCeiling = up.ceiling * (1.0 - fraction)
        val floor = score(downFloor, upFloor)
        val ceiling = score(downCeiling, upCeiling)
        if (!floor.isFinite() || !ceiling.isFinite()) return null
        val downWork = entry.down.work
        val upWork = entry.up.work
        downWork.expire(stamp, HISTORY_AGE)
        upWork.expire(stamp, HISTORY_AGE)
        return if (downWork.stable && upWork.stable) Forecast(floor, ceiling,
            rateFloor = score(downFloor / downWork.ceiling, upFloor / upWork.ceiling),
            rateCeiling = score(downCeiling / downWork.gain, upCeiling / upWork.gain))
        else Forecast(floor, ceiling)
    }

    private fun score(down: Double, up: Double): Double = minOf(down, up) + maxOf(down, up) / 12.0

    private fun fraction(candidate: Pair<SourceCoordinate, BigFraction>): Double =
        (candidate.second - candidate.floorSplit().second).toDouble()

    private fun validFraction(fraction: Double): Boolean =
        fraction > DISTANCE_TOLERANCE && fraction < 1.0 - DISTANCE_TOLERANCE

    private companion object {
        const val HISTORY_AGE = 128L
        const val DISTANCE_TOLERANCE = 1e-6
        const val MAX_CANDIDATES = 64
        const val MAX_PROBE_WORK = 131_072L
        const val MAX_CUTOFF_PROBES = 4
        const val MIN_SCOPED_WORK = 8_192L
    }
}
