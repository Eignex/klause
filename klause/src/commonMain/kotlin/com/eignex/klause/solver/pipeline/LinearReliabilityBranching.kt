package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpDirectionalSamples
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpProbeDecline
import com.eignex.klause.lp.engine.LpProbeMetrics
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

private const val HISTORY_AGE = 128L
private const val DISTANCE_TOLERANCE = 1e-6
private const val MAX_CANDIDATES = 64
private const val MAX_PROBE_BATCHES = 4
private const val MAX_PROBE_WORK = 131_072L
private const val MIN_PROBE_WORK_PER_CANDIDATE = 65_536L
private const val WORK_PER_PROBE_CREDIT = 32L
private const val PROBE_BYTES_PER_WORK = 32L
private const val ADMISSION_WORK = 1_024L

internal typealias LinearFractionalCoordinate = Pair<SourceCoordinate, BigFraction>

internal typealias LinearDirectionalProbe = (
    List<LinearFractionalCoordinate>, Long, ExecutionControl, (LpProbeMetrics) -> Unit,
) -> List<LpDirectionalGain>?

internal class LinearReliabilityBranching(
    private val scope: SourceScope,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private class Direction {
        val checked = LpDirectionalSamples()
        val probed = LpDirectionalSamples()

        fun reliable(stamp: Long): LpDirectionalSamples? {
            checked.expire(stamp, HISTORY_AGE)
            if (checked.stable) return checked
            probed.expire(stamp, HISTORY_AGE)
            return probed.takeIf { it.stable }
        }

        fun hasRecentChecked(stamp: Long): Boolean = checked.isRecent(stamp)

        fun hasRecentProbe(stamp: Long): Boolean = probed.isRecent(stamp)

        private fun LpDirectionalSamples.isRecent(stamp: Long): Boolean =
            stable && stamp - previousStamp <= HISTORY_AGE
    }

    private class History {
        val down = Direction()
        val up = Direction()

        fun needsOneSide(stamp: Long): Boolean {
            val checkedDown = down.hasRecentChecked(stamp)
            val checkedUp = up.hasRecentChecked(stamp)
            return when {
                checkedDown == checkedUp -> false
                checkedDown -> !up.hasRecentProbe(stamp)
                else -> !down.hasRecentProbe(stamp)
            }
        }
    }

    internal class Parent(
        val coordinate: SourceCoordinate, val value: BigFraction, val fraction: Double,
    )

    private val history = MutableIntObjectMap<History>()
    private var stamp = 0L
    private var probeBatches = 0
    private var probeAvailable = true
    private var probeWork = 0L
    private var policyWork = 0L

    fun beginObservation() {
        if (stamp < Long.MAX_VALUE) stamp++
    }

    fun parent(candidate: LinearFractionalCoordinate, bound: SourceEvidence?, condition: SourceCondition): Parent? {
        val value = boundValue(bound, condition) ?: return null
        if (!pay(8L, 64L)) return null
        val fraction = fraction(candidate)
        if (!validFraction(fraction)) return null
        return Parent(candidate.first, value, fraction)
    }

    fun observeChild(parent: Parent, upper: Boolean, bound: SourceEvidence?, condition: SourceCondition) {
        val child = boundValue(bound, condition) ?: return
        if (!pay(8L)) return
        val delta = if (scope.objective?.sense == ObjectiveSense.MINIMIZE) child - parent.value
        else parent.value - child
        val gain = delta.toDouble() / if (upper) parent.fraction else 1.0 - parent.fraction
        if (!gain.isFinite() || gain < 0.0) return
        val entry = entry(parent.coordinate) ?: return
        val direction = (if (upper) entry.down else entry.up).checked
        direction.expire(stamp, HISTORY_AGE)
        direction.add(gain, stamp)
        observe(if (upper) "BoundDown" else "BoundUp", 1L)
    }

    private class Forecast(val floor: Double, val ceiling: Double) {
        fun separatedFrom(other: Forecast?): Boolean = other != null && floor > other.ceiling
    }

    fun recommend(
        candidates: List<LinearFractionalCoordinate>, probe: LinearDirectionalProbe?,
    ): LinearFractionalCoordinate? {
        if (candidates.size < 2 || !pay(8L)) return null
        val baseline = candidates.first()
        val baselineFraction = fraction(baseline)
        if (!validFraction(baselineFraction)) return null
        var baselineForecast = prediction(baseline.first, baselineFraction)
        var best: LinearFractionalCoordinate? = null
        var bestForecast: Forecast? = null
        var cold: LinearFractionalCoordinate? = null
        var coldBalance = 0.0
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val fraction = fraction(candidate)
            if (!validFraction(fraction)) continue
            val forecast = prediction(candidate.first, fraction)
            if (forecast != null) {
                if (forecast.floor > (bestForecast?.floor ?: Double.NEGATIVE_INFINITY)) {
                    best = candidate
                    bestForecast = forecast
                }
            } else {
                val balance = minOf(fraction, 1.0 - fraction)
                if (balance > coldBalance) {
                    cold = candidate
                    coldBalance = balance
                }
            }
        }
        val measured = probe?.let {
            if (bestForecast?.separatedFrom(baselineForecast) == true) return@let null
            val missingBaseline = baselineForecast == null
            val challenger = cold
            if (challenger == null && (!missingBaseline || best == null)) return@let null
            val wanted = if (!missingBaseline) listOf(checkNotNull(challenger))
            else if (challenger == null) listOf(baseline) else listOf(challenger, baseline)
            measure(wanted, it)?.let { wanted.zip(it) }
        }
        measured?.forEach { (candidate, values) ->
            val fraction = fraction(candidate)
            if (!retainProbe(candidate.first, fraction, values)) return@forEach
            val forecast = prediction(candidate.first, fraction) ?: return@forEach
            if (candidate === baseline) baselineForecast = forecast
            else if (forecast.floor > (bestForecast?.floor ?: Double.NEGATIVE_INFINITY)) {
                best = candidate
                bestForecast = forecast
            }
        }
        if (bestForecast?.separatedFrom(baselineForecast) != true || cancellation()) return null
        observe(if (measured == null) "RecommendationsFromHistory" else "RecommendationsAfterProbe", 1L)
        return best
    }

    private fun entry(coordinate: SourceCoordinate): History? {
        history[coordinate.id]?.let { return it }
        if (!pay(8L, 320L)) return null
        return History().also { history.put(coordinate.id, it) }
    }

    private fun retainProbe(coordinate: SourceCoordinate, fraction: Double, gain: LpDirectionalGain): Boolean {
        val down = gain.down / fraction
        val up = gain.up / (1.0 - fraction)
        if (!down.isFinite() || !up.isFinite() || down < 0.0 || up < 0.0 || !pay(8L)) return false
        val entry = entry(coordinate) ?: return false
        entry.down.probed.expire(stamp, HISTORY_AGE)
        entry.up.probed.expire(stamp, HISTORY_AGE)
        if (entry.down.probed.count > 0 && entry.down.probed.stamp == stamp) return false
        entry.down.probed.add(down, stamp)
        entry.up.probed.add(up, stamp)
        observe("ProbeSamples", 1L)
        return true
    }

    private fun measure(
        candidates: List<LinearFractionalCoordinate>,
        probe: LinearDirectionalProbe,
    ): List<LpDirectionalGain>? {
        if (probeBatches >= MAX_PROBE_BATCHES || !budget.optionalOperationAvailable || cancellation()) return null
        val allocationCapacity = funding.remainingAllocation / PROBE_BYTES_PER_WORK / 8L
        val ordinaryWork = funding.spent - probeWork - policyWork
        val credit = ordinaryWork / WORK_PER_PROBE_CREDIT - probeWork
        val allowance = minOf(MAX_PROBE_WORK, funding.availableWork / 8L, allocationCapacity, credit)
        if (allowance >= MIN_PROBE_WORK_PER_CANDIDATE / 2L) {
            val oneSide = candidates.count { history[it.first.id]?.needsOneSide(stamp) == true }.toLong()
            if (oneSide > 0L) {
                observe(if (probeAvailable) "OneCheckedSide" else "OneCheckedSideAfterRetirement", oneSide)
            }
        }
        if (!probeAvailable || allowance < MIN_PROBE_WORK_PER_CANDIDATE * candidates.size) return null
        val allocation = allowance * PROBE_BYTES_PER_WORK
        if (!pay(8L, allocation)) return null
        probeBatches++
        observe("ProbeBatches", 1L)
        observe("ProbeAllocation", allocation)
        val before = funding.spent
        try {
            return budget.runPairing(emptyList(), 0, cancellation) { token ->
                budget.observe(preparation = ADMISSION_WORK)
                observe("ProbeWork", ADMISSION_WORK)
                val partial = ArrayList<LpDirectionalGain>(candidates.size)
                val childAllowance = allowance - ADMISSION_WORK
                var charged = 0L
                var solveWork = 0L
                var stopAfterPair = false
                var decline: LpProbeDecline? = null
                val probeStop = ExecutionControl { token() || stopAfterPair }
                val complete = probe(candidates, childAllowance, probeStop) { metrics ->
                    budget.observe(preparation = metrics.preparationWork, floatWork = metrics.solveWork)
                    observe("ProbeWork", metrics.work)
                    observe("ProbeChildren", metrics.completed.toLong())
                    charged += metrics.work
                    solveWork += metrics.solveWork
                    metrics.gainSample?.let {
                        if (it.candidate == partial.size) {
                            partial.add(it.gain)
                            if (partial.size < candidates.size && childAllowance - charged < solveWork) {
                                stopAfterPair = true
                                observe("ProbeStoppedAfterPair", 1L)
                            }
                        }
                    }
                    metrics.decline?.let {
                        decline = it
                        if (!stopAfterPair || it != LpProbeDecline.CANCELLED) {
                            observe("ProbeDeclined" + it.name, 1L)
                        }
                    }
                }
                if (token()) return@runPairing null
                if (complete != null) return@runPairing complete
                if (stopAfterPair) return@runPairing partial
                if (decline == LpProbeDecline.ALLOWANCE && partial.isEmpty()) {
                    probeAvailable = false
                    observe("ProbesRetired", 1L)
                }
                partial.takeIf {
                    it.isNotEmpty() && (decline == LpProbeDecline.ALLOWANCE || decline == LpProbeDecline.CHILD)
                }
            }
        } finally {
            probeWork += funding.spent - before
        }
    }

    private fun boundValue(evidence: SourceEvidence?, condition: SourceCondition): BigFraction? {
        if (evidence == null || evidence.scope.revision != scope.revision ||
            evidence.scope.objective != scope.objective || evidence.scope.condition !== condition) return null
        return ((evidence.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
    }

    private fun pay(work: Long, bytes: Long = 0L): Boolean {
        if (cancellation() || work >= funding.availableWork) return false
        if (bytes > funding.remainingAllocation / 8L) return false
        if (bytes > 0L && !funding.reserveAllocation(bytes)) return false
        budget.observe(preparation = work)
        policyWork += work
        observe("PolicyWork", work)
        return true
    }

    private fun prediction(coordinate: SourceCoordinate, fraction: Double): Forecast? {
        val entry = history[coordinate.id] ?: return null
        val down = entry.down.reliable(stamp) ?: return null
        val up = entry.up.reliable(stamp) ?: return null
        val downDistance = fraction
        val upDistance = 1.0 - fraction
        val minGain = score(down.gain * downDistance, up.gain * upDistance)
        val maxGain = score(down.ceiling * downDistance, up.ceiling * upDistance)
        return Forecast(minGain, maxGain).takeIf { minGain.isFinite() && maxGain.isFinite() }
    }

    private fun score(down: Double, up: Double): Double = minOf(down, up) + maxOf(down, up) / 12.0

    private fun fraction(candidate: LinearFractionalCoordinate): Double =
        (candidate.second - candidate.floorSplit().second).toDouble()

    private fun validFraction(fraction: Double): Boolean =
        fraction > DISTANCE_TOLERANCE && fraction < 1.0 - DISTANCE_TOLERANCE
}
