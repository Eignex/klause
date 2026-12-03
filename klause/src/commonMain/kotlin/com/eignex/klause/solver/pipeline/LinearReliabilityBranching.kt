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
        val allocation = LpDirectionalSamples()
    }

    private class History {
        val down = Direction()
        val up = Direction()
    }

    private class Forecast(
        val floor: Double, val ceiling: Double, val rateFloor: Double? = null, val rateCeiling: Double? = null,
        val allocationFloor: Double = 0.0, val allocationCeiling: Double = Double.POSITIVE_INFINITY,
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
        parent: Parent, upper: Boolean, bound: SourceEvidence?, condition: SourceCondition, work: Long, allocation: Long,
    ) {
        val child = boundValue(bound, condition) ?: return
        if (!pay(8L)) return
        val minimizes = source.objective?.sense == ObjectiveSense.MINIMIZE
        val delta = if (minimizes) child - parent.value else parent.value - child
        val gain = delta.toDouble() / if (upper) parent.fraction else 1.0 - parent.fraction
        if (!gain.isFinite() || gain < 0.0) return
        val entry = history[parent.coordinate.id] ?: run {
            if (!pay(8L, 640L)) return
            History().also { history.put(parent.coordinate.id, it) }
        }
        val direction = if (upper) entry.down else entry.up
        direction.gain.expire(stamp, HISTORY_AGE)
        direction.gain.add(gain, stamp)
        direction.work.expire(stamp, HISTORY_AGE)
        direction.work.add(maxOf(1L, work).toDouble(), stamp)
        direction.allocation.expire(stamp, HISTORY_AGE)
        direction.allocation.add(allocation.toDouble(), stamp)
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
            if (forecast.allocationFloor > baseline.allocationCeiling) {
                observe("AllocationDeclines", 1L)
                continue
            }
            if (forecast.preferredTo(bestForecast, baseline)) {
                best = candidate
                bestForecast = forecast
            }
        }
        if (bestForecast?.separatedFrom(baseline) != true || !pay(1L, 64L)) return null
        observe("RecommendationsFromHistory", 1L)
        return best
    }

    private fun boundValue(evidence: SourceEvidence?, condition: SourceCondition): BigFraction? {
        if (evidence == null || evidence.scope.revision != source.revision ||
            evidence.scope.objective != source.objective || evidence.scope.condition !== condition) return null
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
        val downAllocation = entry.down.allocation
        val upAllocation = entry.up.allocation
        downAllocation.expire(stamp, HISTORY_AGE)
        upAllocation.expire(stamp, HISTORY_AGE)
        val stableWork = downWork.stable && upWork.stable
        val stableAllocation = downAllocation.stable && upAllocation.stable
        return Forecast(floor, ceiling,
            rateFloor = if (stableWork) score(downFloor / downWork.ceiling, upFloor / upWork.ceiling) else null,
            rateCeiling = if (stableWork) score(downCeiling / downWork.gain, upCeiling / upWork.gain) else null,
            allocationFloor = if (stableAllocation) downAllocation.gain + upAllocation.gain else 0.0,
            allocationCeiling = if (stableAllocation) downAllocation.ceiling + upAllocation.ceiling
            else Double.POSITIVE_INFINITY)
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
    }
}
