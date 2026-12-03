package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpDirectionalSamples
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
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

internal enum class SourceReliabilityBranching(val applyHistory: Boolean, val probe: Boolean = false) {
    Automatic(true),
    SourceOrder(false),
    Withheld(false),
    CheckedProbe(true, probe = true),
    CheckedProbeWithheld(true, probe = true),
    CheckedProbeTraining(true, probe = true),
}

internal class LinearReliabilityBranching(
    private val source: SourceScope,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val stop: ExecutionControl,
    private val tracePaidSeed: Boolean = false,
    private val observe: (String, Long) -> Unit,
) {
    internal class Parent(
        val coordinate: SourceCoordinate, val value: BigFraction, val fraction: Double, val condition: SourceCondition,
    )

    private class Direction {
        val gain = LpDirectionalSamples()
        val work = LpDirectionalSamples()
        var seeded = false
        var latest: OrdinarySample? = null
        var previous: OrdinarySample? = null
    }

    private class OrdinarySample(val condition: SourceCondition, val stamp: Long, val gain: Double)

    private class History {
        val down = Direction()
        val up = Direction()
        var paid: PaidSeed? = null
    }

    private class PaidSeed(val condition: SourceCondition, val stamp: Long, downGain: Double, upGain: Double) {
        private var down: Double? = downGain
        private var up: Double? = upGain

        fun take(upper: Boolean): Double? = if (upper) down.also { down = null } else up.also { up = null }
    }

    private class Forecast(
        val floor: Double, val ceiling: Double, val rateFloor: Double? = null, val rateCeiling: Double? = null,
        val seeded: Boolean = false,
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
    private var lastProbeCoordinate = -1
    private var tracedSeed: PaidSeed? = null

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
        return Parent(candidate.first, value, fraction, condition)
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
        direction.seeded = false
        if (!direction.gain.stable) {
            val seed = entry.paid?.takeIf {
                it.stamp < stamp && stamp - it.stamp <= HISTORY_AGE && it.condition != parent.condition
            }
            val paid = seed?.take(upper)
            if (paid != null && maxOf(paid, gain) <= 2.0 * minOf(paid, gain)) {
                direction.gain.add(paid, checkNotNull(seed).stamp)
                direction.seeded = true
                observe("ProbeSeedCorroborated", 1L)
            }
        }
        direction.gain.add(gain, stamp)
        direction.work.expire(stamp, HISTORY_AGE)
        direction.work.add(maxOf(1L, work).toDouble(), stamp)
        if (tracePaidSeed && tracedSeed == null && pay(1L, 48L)) {
            direction.previous = direction.latest
            direction.latest = OrdinarySample(parent.condition, stamp, gain)
        }
        observe(if (upper) "BoundDown" else "BoundUp", 1L)
    }

    fun recommend(
        candidates: List<Pair<SourceCoordinate, BigFraction>>, condition: SourceCondition? = null,
        onSeededChoice: () -> Unit = {},
    ): Pair<SourceCoordinate, BigFraction>? {
        if (candidates.size < 2 || !pay(8L)) return null
        val first = candidates.first()
        val firstFraction = fraction(first)
        if (!validFraction(firstFraction)) return null
        val ordinaryBaseline = prediction(first.first, firstFraction)?.takeUnless { it.seeded }
        val seed = tracedSeed
        if (seed != null && condition != null && stamp - seed.stamp in 1L..HISTORY_AGE) {
            traceLaterOffer(candidates, condition, seed, ordinaryBaseline != null)
        }
        val baseline = ordinaryBaseline ?: return null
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
        val selected = bestForecast ?: return null
        if (!selected.separatedFrom(baseline) || !pay(1L, 64L)) return null
        if (selected.seeded) {
            onSeededChoice()
            observe("RecommendationsFromProbeSeed", 1L)
        }
        observe("RecommendationsFromHistory", 1L)
        return best
    }

    fun probe(
        candidates: List<Pair<SourceCoordinate, BigFraction>>, bound: SourceEvidence, condition: SourceCondition,
        training: Boolean = false,
        measure: (Pair<SourceCoordinate, BigFraction>, Long, (LpProbeMetrics) -> Unit) -> LinearCheckedSplit?,
    ): CheckedChoice? {
        val batchLimit = if (training) 1 else MAX_PROBES
        if (probes >= batchLimit || candidates.size < 2 || stop()) return null
        val offered = minOf(MAX_PROBE_WORK, funding.availableWork / 8L, funding.remainingAllocation / 64L,
            (funding.spent - probeWork) / 32L - probeWork)
        if (offered < MAX_PROBE_WORK) return null
        val reference = boundValue(bound, condition) ?: return null
        val first = candidates.first()
        val firstFraction = fraction(first)
        if (!validFraction(firstFraction)) return null
        val baseline = prediction(first.first, firstFraction)
        val challenger = probeCandidate(candidates) ?: return null
        if (!pay(8L)) return null
        probes++
        lastProbeCoordinate = challenger.first.id
        observe("ProbeBatches", 1L)
        observe("ProbeCandidate@" + challenger.first.id, 1L)
        val before = funding.spent
        val pair = try {
            measure(challenger, offered, ::recordProbe)
        } finally {
            val work = funding.spent - before
            probeWork += work
            observe("ProbeChargedWork", work)
        } ?: return null
        val threshold = challenger.floorSplit().second
        val below = boundValue(pair.below, condition.bound(challenger.first, threshold, upper = true),
            matchingCondition = true) ?: return null
        val above = boundValue(pair.above, condition.bound(challenger.first, threshold + BigFraction.ONE, upper = false),
            matchingCondition = true) ?: return null
        observe("ProbeCheckedSourcePairs", 1L)
        val minimizes = source.objective?.sense == ObjectiveSense.MINIMIZE
        val downGain = (if (minimizes) below - reference else reference - below).toDouble()
        val upGain = (if (minimizes) above - reference else reference - above).toDouble()
        if (!downGain.isFinite() || !upGain.isFinite() || minOf(downGain, upGain) <= 0.0 || stop()) return null
        observe("ProbePositivePairs", 1L)
        if (training) {
            val fraction = fraction(challenger)
            val downSample = downGain / fraction
            val upSample = upGain / (1.0 - fraction)
            val entry = history[challenger.first.id]
            if (entry != null && downSample.isFinite() && upSample.isFinite() && pay(8L, 64L)) {
                val paid = PaidSeed(condition, stamp, downSample, upSample)
                entry.paid = paid
                if (tracePaidSeed) {
                    tracedSeed = paid
                    tracePriorSample("Down", entry.down.latest, "Latest", condition, downSample)
                    tracePriorSample("Down", entry.down.previous, "Previous", condition, downSample)
                    tracePriorSample("Up", entry.up.latest, "Latest", condition, upSample)
                    tracePriorSample("Up", entry.up.previous, "Previous", condition, upSample)
                }
                observe("ProbeSeedStored", 1L)
            }
            return null
        }
        if (baseline != null && score(downGain, upGain) <= baseline.ceiling) return null
        observe("RecommendationsFromProbe", 1L)
        return CheckedChoice(challenger, pair)
    }

    private fun tracePriorSample(
        direction: String, sample: OrdinarySample?, recency: String, condition: SourceCondition, paid: Double,
    ) {
        val stage = "ProbeSeedPrior$direction$recency"
        if (sample == null) {
            observe(stage + "Missing", 1L)
            return
        }
        val age = stamp - sample.stamp
        observe(stage + "Age", age)
        observe(stage + when {
            sample.condition == condition -> "SameParent"
            age > HISTORY_AGE -> "Expired"
            maxOf(paid, sample.gain) > 2.0 * minOf(paid, sample.gain) -> "DistinctOutOfRange"
            else -> "DistinctInRange"
        }, 1L)
    }

    private fun traceLaterOffer(
        candidates: List<Pair<SourceCoordinate, BigFraction>>, condition: SourceCondition, seed: PaidSeed,
        ordinaryBaseline: Boolean,
    ) {
        val limit = minOf(candidates.size, MAX_CANDIDATES)
        if (!pay(limit.toLong())) return
        for (index in 0 until limit) {
            if (candidates[index].first.id != lastProbeCoordinate) continue
            val stage = when {
                condition == seed.condition -> "SameParent"
                index == 0 -> "SourceOrder"
                !ordinaryBaseline -> "DistinctNoReference"
                else -> "DistinctWithReference"
            }
            observe("ProbeSeedLaterOffer" + stage, 1L)
            return
        }
    }

    private fun probeCandidate(candidates: List<Pair<SourceCoordinate, BigFraction>>): Pair<SourceCoordinate, BigFraction>? {
        var best: Pair<SourceCoordinate, BigFraction>? = null
        var bestBalance = 0.0
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            if (candidate.first.id == lastProbeCoordinate) continue
            val observed = history[candidate.first.id] ?: continue
            val fraction = fraction(candidate)
            if (!validFraction(fraction) || prediction(candidate.first, fraction) != null) continue
            observed.down.gain.expire(stamp, HISTORY_AGE)
            observed.up.gain.expire(stamp, HISTORY_AGE)
            if (!observed.down.gain.observed && !observed.up.gain.observed) continue
            val balance = minOf(fraction, 1.0 - fraction)
            if (balance > bestBalance) {
                best = candidate
                bestBalance = balance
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
        observe("ProbeFloatWork", metrics.solveWork)
        observe("ProbeAllocation", metrics.modeledAllocation)
        metrics.preflight?.let {
            observe("ProbePreflightWorkspaceWork", it.workspaceWork)
            observe("ProbePreflightScalarWork", it.scalarWork)
            it.stop?.let { stage -> observe("ProbePreflight" + stage.name, 1L) }
        }
        metrics.numerical?.let {
            observe("ProbePivots", it.pivots.toLong())
            observe("ProbeNumerical" + (it.termination?.name ?: "UNREPORTED"), 1L)
        }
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
        val seeded = entry.down.seeded || entry.up.seeded
        downWork.expire(stamp, HISTORY_AGE)
        upWork.expire(stamp, HISTORY_AGE)
        return if (!seeded && downWork.stable && upWork.stable) Forecast(floor, ceiling,
            rateFloor = score(downFloor / downWork.ceiling, upFloor / upWork.ceiling),
            rateCeiling = score(downCeiling / downWork.gain, upCeiling / upWork.gain))
        else Forecast(floor, ceiling, seeded = seeded)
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
        const val MAX_PROBES = 2
        const val MAX_PROBE_WORK = 131_072L
    }
}
