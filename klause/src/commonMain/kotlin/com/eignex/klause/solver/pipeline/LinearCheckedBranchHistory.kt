package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpDirectionalSamples
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.floorSplit
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

internal enum class SourceReliabilityBranching {
    Automatic,
    SourceOrder,
    Withheld,
}

internal typealias LinearFractionalCoordinate = Pair<SourceCoordinate, BigFraction>

internal class LinearCheckedBranchHistory(
    private val sourceScope: SourceScope,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    class Parent(val coordinate: SourceCoordinate, val bound: BigFraction, val fraction: Double)

    private class Direction {
        val gain = LpDirectionalSamples()
        val work = LpDirectionalSamples()
    }

    private class History {
        val down = Direction()
        val up = Direction()
    }

    @Suppress("LongParameterList")
    private class Forecast(
        val floor: Double,
        val ceiling: Double,
        val weakerGain: Double,
        val strongerGain: Double,
        val strongerCeiling: Double,
        private val rateFloor: Double = Double.NaN,
        private val rateCeiling: Double = Double.NaN,
        private val workFloor: Double = Double.NaN,
        private val workCeiling: Double = Double.NaN,
    ) {
        fun floorAgainst(other: Forecast): Double =
            if (rateFloor.isNaN() || other.rateFloor.isNaN()) floor else rateFloor

        fun ceilingAgainst(other: Forecast): Double =
            if (rateCeiling.isNaN() || other.rateFloor.isNaN()) ceiling else rateCeiling

        fun expectsExtraClosure(other: Forecast, distance: Double): Boolean =
            distance > 0.0 && distance.isFinite() && strongerGain >= distance && other.strongerCeiling < distance

        fun cheaperWithZeroGain(other: Forecast): Boolean =
            ceiling == 0.0 && other.ceiling == 0.0 && workCeiling < other.workFloor

        fun preferredTo(other: Forecast): Boolean = if (ceiling == 0.0 && other.ceiling == 0.0) {
            workCeiling < other.workCeiling
        } else floorAgainst(other) > other.floorAgainst(this)
    }

    private val history = MutableIntObjectMap<History>()
    private var stamp = 0L

    fun beginObservation() {
        if (stamp < Long.MAX_VALUE) stamp++
    }

    fun parent(candidate: LinearFractionalCoordinate, evidence: SourceEvidence?, condition: SourceCondition): Parent? {
        val value = checkedBound(evidence, condition) ?: return null
        if (!pay(8L, 64L)) return null
        val fraction = fraction(candidate)
        if (!validFraction(fraction)) return null
        return Parent(candidate.first, value, fraction)
    }

    fun observeChild(parent: Parent, down: Boolean, evidence: SourceEvidence?, condition: SourceCondition, work: Long) {
        val bound = checkedBound(evidence, condition) ?: return
        if (!pay(8L)) return
        val change = if (sourceScope.objective?.sense == ObjectiveSense.MINIMIZE) bound - parent.bound
        else parent.bound - bound
        val gain = change.toDouble() / if (down) parent.fraction else 1.0 - parent.fraction
        if (!gain.isFinite() || gain < 0.0) return
        val entry = history[parent.coordinate.id] ?: run {
            if (!pay(8L, 512L)) return
            History().also { history.put(parent.coordinate.id, it) }
        }
        val direction = if (down) entry.down else entry.up
        direction.gain.expire(stamp, HISTORY_AGE)
        direction.gain.add(gain, stamp)
        direction.work.expire(stamp, HISTORY_AGE)
        direction.work.add(maxOf(1L, work).toDouble(), stamp)
        observe(if (down) "BoundDown" else "BoundUp", 1L)
    }

    fun recommend(
        candidates: List<LinearFractionalCoordinate>,
        evidence: SourceEvidence? = null,
        condition: SourceCondition = sourceScope.condition,
        incumbent: BigFraction? = null,
    ): LinearFractionalCoordinate? {
        if (candidates.size < 2 || !pay(8L)) return null
        val baseline = forecast(candidates.first()) ?: return null
        var best: LinearFractionalCoordinate? = null
        var bestForecast: Forecast? = null
        var cutoffDistance = Double.NaN
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val predicted = forecast(candidate) ?: continue
            val separated = predicted.floorAgainst(baseline) > baseline.ceilingAgainst(predicted)
            if (!separated && !predicted.cheaperWithZeroGain(baseline)) continue
            if (separated && !(predicted.weakerGain > 0.0)) {
                if (cutoffDistance.isNaN()) cutoffDistance = distanceToCutoff(incumbent, evidence, condition)
                if (!predicted.expectsExtraClosure(baseline, cutoffDistance)) {
                    observe("HistoryDeclinedWithoutCutoffGain", 1L)
                    continue
                }
            }
            val prior = bestForecast
            if (prior == null || predicted.preferredTo(prior)) {
                best = candidate
                bestForecast = predicted
            }
        }
        if (best == null || !pay(1L, 64L)) return null
        val selected = checkNotNull(bestForecast)
        if (selected.ceiling == 0.0) observe("RecommendationsOnZeroGain", 1L)
        else if (selected.weakerGain == 0.0) observe("RecommendationsReachingCutoff", 1L)
        observe("RecommendationsFromHistory", 1L)
        return best
    }

    private fun distanceToCutoff(
        incumbent: BigFraction?, evidence: SourceEvidence?, condition: SourceCondition,
    ): Double {
        val parent = checkedBound(evidence, condition)
        if (incumbent == null || parent == null || !pay(8L)) return 0.0
        return (if (sourceScope.objective?.sense == ObjectiveSense.MINIMIZE) incumbent - parent
        else parent - incumbent).toDouble()
    }

    private fun forecast(candidate: LinearFractionalCoordinate): Forecast? {
        val entry = history[candidate.first.id] ?: return null
        val down = entry.down.gain
        val up = entry.up.gain
        down.expire(stamp, HISTORY_AGE)
        if (!down.stable) return null
        up.expire(stamp, HISTORY_AGE)
        if (!up.stable) return null
        val fraction = fraction(candidate)
        if (!validFraction(fraction)) return null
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
        val weakerGain = minOf(downFloor, upFloor)
        val strongerGain = maxOf(downFloor, upFloor)
        val strongerCeiling = maxOf(downCeiling, upCeiling)
        if (!downWork.stable || !upWork.stable) {
            return Forecast(floor, ceiling, weakerGain, strongerGain, strongerCeiling)
        }
        return Forecast(floor, ceiling, weakerGain, strongerGain, strongerCeiling,
            rateFloor = score(downFloor / downWork.ceiling, upFloor / upWork.ceiling),
            rateCeiling = score(downCeiling / downWork.gain, upCeiling / upWork.gain),
            workFloor = downWork.gain + upWork.gain,
            workCeiling = downWork.ceiling + upWork.ceiling)
    }

    private fun checkedBound(evidence: SourceEvidence?, condition: SourceCondition): BigFraction? {
        if (evidence == null || evidence.scope.revision != sourceScope.revision ||
            evidence.scope.objective != sourceScope.objective || evidence.scope.condition !== condition) return null
        return ((evidence.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
    }

    private fun pay(work: Long, bytes: Long = 0L): Boolean {
        if (stop() || work >= funding.availableWork || bytes > funding.remainingAllocation / 8L) return false
        if (bytes > 0L && !funding.reserveAllocation(bytes)) return false
        budget.observe(preparation = work)
        observe("PolicyWork", work)
        return true
    }

    private fun score(down: Double, up: Double): Double = minOf(down, up) + maxOf(down, up) / 12.0

    private fun fraction(candidate: LinearFractionalCoordinate): Double =
        (candidate.second - candidate.floorSplit().second).toDouble()

    private fun validFraction(fraction: Double): Boolean =
        fraction > DISTANCE_TOLERANCE && fraction < 1.0 - DISTANCE_TOLERANCE

    private companion object {
        const val HISTORY_AGE = 128L
        const val MAX_CANDIDATES = 64
        const val DISTANCE_TOLERANCE = 1e-6
    }
}
