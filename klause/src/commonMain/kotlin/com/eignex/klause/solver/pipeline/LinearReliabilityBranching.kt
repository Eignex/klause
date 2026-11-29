package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpDirectionalSamples
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpDirectionalGain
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
private const val MAX_PROBE_BATCHES = 6
private const val MAX_PROBE_WORK = 65_536L
private const val MIN_PROBE_WORK = 8_192L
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
    private class History {
        val down = LpDirectionalSamples()
        val up = LpDirectionalSamples()
    }

    internal class Parent(
        val coordinate: SourceCoordinate, val value: BigFraction, val fraction: Double,
    )

    private val history = MutableIntObjectMap<History>()
    private var stamp = 0L
    private var probeBatches = 0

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
        val previous = history[parent.coordinate.id]
        val entry = previous ?: run {
            if (!pay(8L, 192L)) return
            History().also { history.put(parent.coordinate.id, it) }
        }
        val direction = if (upper) entry.down else entry.up
        direction.expire(stamp, HISTORY_AGE)
        direction.add(gain, stamp)
        observe(if (upper) "BoundDown" else "BoundUp", 1L)
    }

    private class Forecast(val closingSides: Int, val balancedGain: Double) {
        fun outranks(other: Forecast?): Boolean = other == null || closingSides > other.closingSides ||
            (closingSides == other.closingSides && balancedGain > other.balancedGain)
    }

    fun recommend(
        candidates: List<LinearFractionalCoordinate>,
        parentBound: SourceEvidence,
        condition: SourceCondition,
        incumbent: BigFraction,
        probe: LinearDirectionalProbe?,
    ): LinearFractionalCoordinate? {
        if (candidates.size < 2 || !pay(8L)) return null
        val value = boundValue(parentBound, condition) ?: return null
        val gap = (if (scope.objective?.sense == ObjectiveSense.MINIMIZE) incumbent - value else value - incumbent)
            .toDouble()
        if (!gap.isFinite() || gap <= 0.0) return null
        val baseline = candidates.first()
        val baselineFraction = fraction(baseline)
        if (!validFraction(baselineFraction)) return null
        var baselineForecast = prediction(baseline.first, baselineFraction, gap)
        if (baselineForecast?.closingSides == 2) return null
        var best = baseline
        var bestForecast: Forecast? = null
        var cold: LinearFractionalCoordinate? = null
        var coldBalance = 0.0
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val fraction = fraction(candidate)
            if (!validFraction(fraction)) continue
            val forecast = prediction(candidate.first, fraction, gap)
            if (forecast != null) {
                if (forecast.outranks(bestForecast)) {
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
            if (bestForecast.closesMoreThan(baselineForecast)) return@let null
            val missingBaseline = baselineForecast == null
            val challenger = cold
            if (challenger == null && (!missingBaseline || best === baseline)) return@let null
            val wanted = if (!missingBaseline) listOf(checkNotNull(challenger))
            else if (challenger == null) listOf(baseline) else listOf(baseline, challenger)
            measure(wanted, it)?.let { wanted.zip(it) }
        }
        measured?.forEach { (candidate, values) ->
            val forecast = forecast(values.down, values.up, gap) ?: return@forEach
            if (candidate === baseline) baselineForecast = forecast
            else if (forecast.outranks(bestForecast)) {
                best = candidate
                bestForecast = forecast
            }
        }
        if (!bestForecast.closesMoreThan(baselineForecast) || cancellation()) return null
        observe(if (measured == null) "RecommendationsFromBounds" else "RecommendationsFromProbes", 1L)
        return best
    }

    private fun measure(
        candidates: List<LinearFractionalCoordinate>,
        probe: LinearDirectionalProbe,
    ): List<LpDirectionalGain>? {
        if (probeBatches >= MAX_PROBE_BATCHES || !budget.optionalOperationAvailable || cancellation()) return null
        val allocationCapacity = funding.remainingAllocation / PROBE_BYTES_PER_WORK / 8L
        val allowance = minOf(MAX_PROBE_WORK, funding.availableWork / 8L, allocationCapacity)
        if (allowance < MIN_PROBE_WORK) return null
        val allocation = allowance * PROBE_BYTES_PER_WORK
        if (!pay(8L, allocation)) return null
        probeBatches++
        observe("ProbeBatches", 1L)
        observe("ProbeAllocation", allocation)
        return budget.runPairing(emptyList(), 0, cancellation) { token ->
            observe("ProbeWork", ADMISSION_WORK)
            probe(candidates, allowance - ADMISSION_WORK, token) { metrics ->
                budget.observe(preparation = metrics.preparationWork, floatWork = metrics.solveWork)
                observe("ProbeWork", metrics.work)
                observe("ProbeChildren", metrics.completed.toLong())
                metrics.decline?.let { observe("ProbeDeclined" + it.name, 1L) }
            }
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
        observe("PolicyWork", work)
        return true
    }

    private fun prediction(coordinate: SourceCoordinate, fraction: Double, gap: Double): Forecast? {
        val entry = history[coordinate.id] ?: return null
        entry.down.expire(stamp, HISTORY_AGE)
        entry.up.expire(stamp, HISTORY_AGE)
        if (!entry.down.stable || !entry.up.stable) return null
        return forecast(entry.down.gain * fraction, entry.up.gain * (1.0 - fraction), gap)
    }

    private fun forecast(down: Double, up: Double, gap: Double): Forecast? {
        val gain = minOf(down, up) + maxOf(down, up) / 6.0
        if (!gain.isFinite()) return null
        val margin = gap * 1.05
        val closing = when {
            minOf(down, up) >= margin -> 2
            maxOf(down, up) >= margin -> 1
            else -> 0
        }
        return Forecast(closing, gain)
    }

    private fun Forecast?.closesMoreThan(baseline: Forecast?): Boolean =
        this != null && baseline != null && closingSides > baseline.closingSides

    private fun fraction(candidate: LinearFractionalCoordinate): Double =
        (candidate.second - candidate.floorSplit().second).toDouble()

    private fun validFraction(fraction: Double): Boolean =
        fraction > DISTANCE_TOLERANCE && fraction < 1.0 - DISTANCE_TOLERANCE
}
