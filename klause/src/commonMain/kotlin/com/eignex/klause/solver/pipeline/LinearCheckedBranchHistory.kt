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
    class Parent(val coordinate: SourceCoordinate, val bound: BigFraction, val fraction: Double) {
        var firstSampleStamp = -1L
        var downGain = Double.NaN
        var upGain = Double.NaN
        var downWork = 0.0
        var upWork = 0.0
        val paired: Boolean get() = downGain.isFinite() && upGain.isFinite()
    }

    private class Direction {
        val gain = LpDirectionalSamples()
        val work = LpDirectionalSamples()

        fun observe(gainValue: Double, workValue: Double, stamp: Long) {
            gain.expire(stamp, HISTORY_AGE)
            gain.add(gainValue, stamp)
            work.expire(stamp, HISTORY_AGE)
            work.add(workValue, stamp)
        }
    }

    private class History(val parentBound: BigFraction) {
        val down = Direction()
        val up = Direction()
    }

    private class Forecast(
        val floor: Double,
        val ceiling: Double,
        val rateFloor: Double? = null,
        val rateCeiling: Double? = null,
    ) {
        fun floorAgainst(other: Forecast): Double = if (other.rateFloor != null) rateFloor ?: floor else floor
        fun ceilingAgainst(other: Forecast): Double = if (other.rateFloor != null) rateCeiling ?: ceiling else ceiling
    }

    private val history = MutableIntObjectMap<History>()
    private var stamp = 0L

    fun beginObservation() {
        if (stamp < Long.MAX_VALUE) stamp++
    }

    fun parent(candidate: LinearFractionalCoordinate, evidence: SourceEvidence?, condition: SourceCondition): Parent? {
        val value = checkedBound(evidence, condition) ?: return null
        if (!pay(8L, 112L)) return null
        val fraction = fraction(candidate)
        if (!validFraction(fraction)) return null
        return Parent(candidate.first, value, fraction)
    }

    fun observeChild(parent: Parent, down: Boolean, evidence: SourceEvidence?, condition: SourceCondition, work: Long) {
        if (parent.paired) return
        val bound = checkedBound(evidence, condition) ?: return
        if (!pay(8L)) return
        val change = if (sourceScope.objective?.sense == ObjectiveSense.MINIMIZE) bound - parent.bound
        else parent.bound - bound
        val gain = change.toDouble() / if (down) parent.fraction else 1.0 - parent.fraction
        if (!gain.isFinite() || gain < 0.0) return
        if (parent.firstSampleStamp == -1L) parent.firstSampleStamp = stamp
        if (stamp - parent.firstSampleStamp > HISTORY_AGE) return
        val effort = maxOf(1L, work).toDouble()
        if (down) {
            parent.downGain = gain
            parent.downWork = effort
        } else {
            parent.upGain = gain
            parent.upWork = effort
        }
        observe(if (down) "BoundDown" else "BoundUp", 1L)
        if (!parent.paired) return
        val entry = history[parent.coordinate.id]?.takeIf { it.parentBound == parent.bound } ?: run {
            if (!pay(8L, 512L)) return
            History(parent.bound).also { history.put(parent.coordinate.id, it) }
        }
        entry.down.observe(parent.downGain, parent.downWork, stamp)
        entry.up.observe(parent.upGain, parent.upWork, stamp)
        observe("PairedParentObservations", 1L)
    }

    fun recommend(
        candidates: List<LinearFractionalCoordinate>,
        evidence: SourceEvidence?,
        condition: SourceCondition,
    ): LinearFractionalCoordinate? {
        if (candidates.size < 2 || !pay(8L)) return null
        val parentBound = checkedBound(evidence, condition) ?: return null
        val baseline = forecast(candidates.first(), parentBound) ?: return null
        var best: LinearFractionalCoordinate? = null
        var bestForecast: Forecast? = null
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val predicted = forecast(candidate, parentBound) ?: continue
            if (!(predicted.floorAgainst(baseline) > baseline.ceilingAgainst(predicted))) continue
            val prior = bestForecast
            if (prior == null || predicted.floorAgainst(prior) > prior.floorAgainst(predicted)) {
                best = candidate
                bestForecast = predicted
            }
        }
        if (best == null || !pay(1L, 64L)) return null
        observe("RecommendationsFromHistory", 1L)
        return best
    }

    private fun forecast(candidate: LinearFractionalCoordinate, parentBound: BigFraction): Forecast? {
        val entry = history[candidate.first.id] ?: return null
        if (entry.parentBound != parentBound) {
            observe("RecommendationsOnOtherParentBoundSkipped", 1L)
            return null
        }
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
        if (!downWork.stable || !upWork.stable) return Forecast(floor, ceiling)
        return Forecast(floor, ceiling,
            rateFloor = score(downFloor / downWork.ceiling, upFloor / upWork.ceiling),
            rateCeiling = score(downCeiling / downWork.gain, upCeiling / upWork.gain))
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
