package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.LpDirectionalSamples
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpProbeDecline
import com.eignex.klause.lp.engine.LpProbeFirstChild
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
private const val MAX_LOCAL_PROBE_WORK = 262_144L
private const val REFERENCE_ROUNDOFF_ULPS = 2
private const val MIN_PROBE_WORK_PER_CANDIDATE = 65_536L
private const val COLD_PROBE_WORK_LIMIT = 8_192L
private const val WORK_PER_PROBE_CREDIT = 32L
private const val PROBE_BYTES_PER_WORK = 32L
private const val ADMISSION_WORK = 1_024L

internal typealias LinearFractionalCoordinate = Pair<SourceCoordinate, BigFraction>

internal typealias LinearDirectionalProbe = (
    List<LinearFractionalCoordinate>, Long, ExecutionControl, Int, (LpProbeMetrics) -> Unit,
) -> List<LpDirectionalGain>?

internal typealias LinearSideProbe = (
    LinearFractionalCoordinate, Boolean, Long, ExecutionControl, (LpProbeMetrics) -> Unit,
) -> Double?

internal class LinearReliabilityBranching(
    private val scope: SourceScope,
    private val budget: SourceLpBudget,
    private val funding: SourceLpFunding,
    private val cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    var trace: ((String, Long) -> Unit)? = null
    private enum class ProbeKind { ColdPair, Pair, Side, Reference }

    private enum class Corroboration { Accepted, Stale, ZeroMismatch, Disagreement }

    private class Direction {
        val checked = LpDirectionalSamples()
        val checkedWork = LpDirectionalSamples()
        val probed = LpDirectionalSamples()
        var attemptedCheckedStamp = -1L
        var checkedParentStamp = -1L
        var firstChildStamp = -1L
        var firstChildGain = 0.0
        private var corroborated: LpDirectionalSamples? = null
        private var corroboratedCheckedStamp = -1L
        private var corroboratedFromFirstChild = false

        fun checkedReliable(stamp: Long): Boolean {
            checked.expire(stamp, HISTORY_AGE)
            return checked.stable
        }

        fun hasFreshCheckedHistory(stamp: Long): Boolean = checked.count > 0 && stamp - checked.stamp <= HISTORY_AGE

        fun reliable(stamp: Long): LpDirectionalSamples? {
            if (checkedReliable(stamp)) return checked
            probed.expire(stamp, HISTORY_AGE)
            if (probed.stable) return probed
            val mixed = corroborated ?: return null
            mixed.expire(stamp, HISTORY_AGE)
            return mixed.takeIf { it.stable && checked.count == 1 && checked.stamp == corroboratedCheckedStamp }
        }

        fun canProbe(stamp: Long): Boolean =
            reliable(stamp) == null && checked.count == 1 && checked.stamp < stamp &&
                checked.stamp != attemptedCheckedStamp

        fun corroborate(gain: Double, stamp: Long): Corroboration {
            checked.expire(stamp, HISTORY_AGE)
            if (checked.count != 1 || checked.stamp != attemptedCheckedStamp || checked.stamp >= stamp)
                return Corroboration.Stale
            return mix(gain, stamp)
        }

        fun eligibleFirstChild(stamp: Long): Boolean {
            if (firstChildStamp < 0 || stamp - firstChildStamp > HISTORY_AGE) return false
            return checked.count == 1 && checkedParentStamp != firstChildStamp && checked.stamp != firstChildStamp
        }

        fun corroborateFirstChild(): Corroboration {
            val stamp = firstChildStamp
            firstChildStamp = -1L
            return mix(firstChildGain, stamp, fromFirstChild = true)
        }

        fun usesFirstChild(samples: LpDirectionalSamples): Boolean =
            corroboratedFromFirstChild && samples === corroborated

        private fun mix(gain: Double, stamp: Long, fromFirstChild: Boolean = false): Corroboration {
            if (maxOf(checked.gain, gain) > 2.0 * minOf(checked.gain, gain)) {
                return if (checked.gain == 0.0 || gain == 0.0) Corroboration.ZeroMismatch
                else Corroboration.Disagreement
            }
            corroboratedCheckedStamp = checked.stamp
            corroboratedFromFirstChild = fromFirstChild
            corroborated = LpDirectionalSamples().apply {
                if (checked.stamp < stamp) {
                    add(checked.gain, checked.stamp)
                    add(gain, stamp)
                } else {
                    add(gain, stamp)
                    add(checked.gain, checked.stamp)
                }
            }
            return Corroboration.Accepted
        }
    }

    private class History {
        val down = Direction()
        val up = Direction()

        fun direction(upper: Boolean): Direction = if (upper) down else up

        fun hasFreshCheckedHistory(stamp: Long): Boolean =
            down.hasFreshCheckedHistory(stamp) || up.hasFreshCheckedHistory(stamp)

        fun missingSide(stamp: Long): Boolean? = when {
            down.checkedReliable(stamp) && up.canProbe(stamp) -> false
            up.checkedReliable(stamp) && down.canProbe(stamp) -> true
            else -> null
        }
    }

    internal class Parent(
        val coordinate: SourceCoordinate, val value: BigFraction, val fraction: Double, val stamp: Long,
    )

    internal class Recommendation(
        val candidate: LinearFractionalCoordinate,
        val fromSideProbe: Boolean,
        val fromReferenceProbe: Boolean,
        val fromFirstChild: Boolean,
        val fromCheckedChallenger: Boolean,
        val fromScopedProbePair: Boolean = false,
    )

    private val history = MutableIntObjectMap<History>()
    private var stamp = 0L
    private var probeBatches = 0
    private var probeAvailable = true
    private var twoCandidateProbeAvailable = true
    private var coldBootstrapAvailable = true
    private var scopedChallengerAttempted = false
    private var referenceProbeUsed = false
    private var retiredFirstChildWork = 0L
    private var probeWork = 0L
    private var policyWork = 0L

    fun beginObservation() {
        if (stamp < Long.MAX_VALUE) stamp++
    }

    fun probeParent(bound: SourceEvidence?, condition: SourceCondition): BigFraction? = boundValue(bound, condition)

    fun parent(candidate: LinearFractionalCoordinate, bound: SourceEvidence?, condition: SourceCondition): Parent? {
        val value = boundValue(bound, condition) ?: return null
        if (!pay(8L, 64L)) return null
        val fraction = fraction(candidate)
        if (!validFraction(fraction)) return null
        return Parent(candidate.first, value, fraction, stamp)
    }

    fun observeChild(
        parent: Parent, upper: Boolean, bound: SourceEvidence?, condition: SourceCondition, work: Long,
    ) {
        val child = boundValue(bound, condition) ?: return
        if (!pay(8L)) return
        val delta = if (scope.objective?.sense == ObjectiveSense.MINIMIZE) child - parent.value
        else parent.value - child
        val gain = delta.toDouble() / if (upper) parent.fraction else 1.0 - parent.fraction
        if (!gain.isFinite() || gain < 0.0) return
        val entry = entry(parent.coordinate) ?: return
        val direction = entry.direction(upper)
        direction.checked.expire(stamp, HISTORY_AGE)
        direction.checked.add(gain, stamp)
        direction.checkedWork.expire(stamp, HISTORY_AGE)
        direction.checkedWork.add(maxOf(1L, work).toDouble(), stamp)
        direction.checkedParentStamp = parent.stamp
        corroborateFirstChild(direction)
        observe(if (upper) "BoundDown" else "BoundUp", 1L)
    }

    private class Forecast(
        val floor: Double,
        val ceiling: Double,
        val fromFirstChild: Boolean = false,
        private val rateFloor: Double? = null,
        private val rateCeiling: Double? = null,
        val coldCandidate: Boolean = false,
    ) {
        fun floorAgainst(other: Forecast): Double = if (other.rateFloor != null) rateFloor ?: floor else floor

        fun ceilingAgainst(other: Forecast): Double = if (other.rateFloor != null) rateCeiling ?: ceiling else ceiling

        fun preferredTo(other: Forecast?, baseline: Forecast?): Boolean {
            if (other == null) return true
            val separated = separatedFrom(baseline)
            if (separated != other.separatedFrom(baseline)) return separated
            return floorAgainst(other) > other.floorAgainst(this)
        }

        fun separatedFrom(other: Forecast?): Boolean =
            other != null && floorAgainst(other) > other.ceilingAgainst(this)
    }

    fun recommend(
        candidates: List<LinearFractionalCoordinate>, probe: LinearDirectionalProbe?,
        sideProbe: LinearSideProbe? = null,
        checkedPairs: Boolean = false,
    ): Recommendation? {
        if (candidates.size < 2 || !pay(8L)) return null
        val baseline = candidates.first()
        val baselineFraction = fraction(baseline)
        if (!validFraction(baselineFraction)) return null
        var baselineForecast = prediction(baseline.first, baselineFraction)
        var best: LinearFractionalCoordinate? = null
        var bestForecast: Forecast? = null
        var cold: LinearFractionalCoordinate? = null
        var coldBalance = 0.0
        var coldHasHistory = false
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val fraction = fraction(candidate)
            if (!validFraction(fraction)) continue
            val forecast = prediction(candidate.first, fraction)
            if (forecast != null) {
                if (forecast.preferredTo(bestForecast, baselineForecast)) {
                    best = candidate
                    bestForecast = forecast
                }
            } else {
                val balance = minOf(fraction, 1.0 - fraction)
                val hasHistory = hasCheckedHistory(candidate)
                if (if (hasHistory == coldHasHistory) balance > coldBalance else hasHistory) {
                    cold = candidate
                    coldBalance = balance
                    coldHasHistory = hasHistory
                }
            }
        }
        fun refreshForecast(candidate: LinearFractionalCoordinate) {
            val forecast = prediction(candidate.first, fraction(candidate)) ?: return
            if (candidate === baseline) baselineForecast = forecast
            else if (forecast.preferredTo(bestForecast, baselineForecast)) {
                best = candidate
                bestForecast = forecast
            }
        }
        trace?.invoke("BaselineKnown", if (baselineForecast == null) 0L else 1L)
        best?.let { trace?.invoke("ChallengerKnown", it.first.id.toLong()) }
        cold?.let { trace?.invoke("ChallengerCold", it.first.id.toLong()) }
        var recommendationOrigin = "RecommendationsFromHistory"
        var fromSideProbe = false
        var fromReferenceProbe = false
        var fromCheckedChallenger = false
        var scopedChallenger: LinearFractionalCoordinate? = null
        fun corroborateSide(probe: LinearSideProbe) {
            val candidate = measureSide(candidates, baselineForecast, bestForecast != null, probe) ?: return
            recommendationOrigin = "RecommendationsAfterSideProbe"
            fromSideProbe = true
            val role = if (candidate === baseline) "Baseline" else "Challenger"
            observe("SideProbeConfirmed" + role, 1L)
            observeSideComparison("Before", baselineForecast, bestForecast)
            refreshForecast(candidate)
            observeSideComparison("After", baselineForecast, bestForecast)
        }
        if (bestForecast?.separatedFrom(baselineForecast) != true && (probe != null || sideProbe != null)) {
            val missingBaseline = baselineForecast == null
            val challenger = cold
            if (challenger != null || (missingBaseline && best != null)) {
                val wanted = if (!missingBaseline) listOf(checkNotNull(challenger))
                else if (challenger == null) listOf(baseline) else listOf(challenger, baseline)
                val deferPair = wanted.size == 2 && !twoCandidateProbeAvailable
                val coldBootstrap = wanted.size == 2 && !coldHasHistory && !hasCheckedHistory(baseline)
                val singleChallenger = checkedPairs && wanted.size == 2 && challenger != null &&
                    !coldBootstrap && !scopedChallengerAttempted
                trace?.invoke("ColdBootstrap", if (coldBootstrap) 1L else 0L)
                val batchesBeforeSide = probeBatches
                if (sideProbe != null && wanted.size == 2 && !coldBootstrap && probeAvailable) {
                    corroborateSide(sideProbe)
                }
                if (probeBatches != batchesBeforeSide) {
                    observe("ProbePairDisplacedBySide", 1L)
                } else if (probeAvailable && probe != null && coldBootstrap && !coldBootstrapAvailable) {
                    observe("ProbeDeferredWithoutCheckedHistory", 1L)
                } else if (probeAvailable && probe != null && deferPair) {
                    observe("ProbeDeferredWithoutReference", 1L)
                } else if (probeAvailable && probe != null) {
                    val measured = if (singleChallenger) listOf(checkNotNull(challenger)) else wanted
                    measure(measured, probe, coldBootstrap, singleChallenger)?.let { measurement ->
                        recommendationOrigin = "RecommendationsAfterProbe"
                        val gains = measurement.pairs
                        for (index in 0 until minOf(gains.size, measured.size)) {
                            val candidate = measured[index]
                            val gain = gains[index]
                            if (candidate !== baseline && measurement.checked(index) &&
                                gain.down.isFinite() && gain.down > 0.0 && gain.up.isFinite() && gain.up > 0.0) {
                                scopedChallenger = candidate
                            }
                            if (retainProbe(candidate.first, fraction(candidate), gain)) {
                                refreshForecast(candidate)
                            }
                        }
                        measurement.firstChild?.let { sample ->
                            val candidate = measured.getOrNull(sample.candidate)
                            if (candidate != null && retainFirstChild(candidate, sample)) refreshForecast(candidate)
                        }
                    }
                } else if (!probeAvailable && sideProbe != null) {
                    corroborateSide(sideProbe)
                }
            }
        }
        if (baselineForecast == null && (bestForecast?.floor ?: 0.0) > 0.0 &&
            !probeAvailable && !referenceProbeUsed && probe != null
        ) {
            if (!hasCheckedHistory(baseline)) {
                observe("ReferenceProbeDeferredWithoutCheckedHistory", 1L)
                if (bestForecast?.coldCandidate == true) {
                    recommendationOrigin = "RecommendationsFromCheckedChallenger"
                    fromCheckedChallenger = true
                } else {
                    observe("CheckedChallengerDeferred", 1L)
                }
            } else measureReference(baseline, probe)?.let {
                // These gains compare the siblings of this split only.
                baselineForecast = it
                recommendationOrigin = "RecommendationsAfterReferenceProbe"
                fromReferenceProbe = true
            }
        }
        trace?.invoke("BaselineAfter", if (baselineForecast == null) 0L else 1L)
        best?.let { trace?.invoke("ChallengerAfter", it.first.id.toLong()) }
        val local = scopedChallenger
        if (local != null && baselineForecast == null && !fromCheckedChallenger && pay(1L, 64L)) {
            // A complete checked pair provides a local fallback when the source-order choice is unpriced.
            trace?.invoke("ScopedProbeChallenger", local.first.id.toLong())
            observe("RecommendationsFromScopedProbePair", 1L)
            return Recommendation(local, false, false, false, false, fromScopedProbePair = true)
        }
        val selected = bestForecast ?: return null
        if ((!fromCheckedChallenger && !selected.separatedFrom(baselineForecast)) || cancellation()) return null
        trace?.invoke("Separated", 1L)
        if (!pay(1L, 64L)) return null
        observe(recommendationOrigin, 1L)
        return Recommendation(checkNotNull(best), fromSideProbe, fromReferenceProbe,
            selected.fromFirstChild || baselineForecast?.fromFirstChild == true, fromCheckedChallenger)
    }

    private fun observeSideComparison(phase: String, baseline: Forecast?, challenger: Forecast?) {
        val stage = when {
            baseline == null && challenger == null -> "Neither"
            baseline == null -> "MissingBaseline"
            challenger == null -> "MissingChallenger"
            challenger.separatedFrom(baseline) -> "Separated"
            else -> "Overlap"
        }
        observe("SideProbe" + phase + stage, 1L)
        if (baseline != null && challenger != null) {
            val challengerFloor = challenger.floorAgainst(baseline)
            val baselineCeiling = baseline.ceilingAgainst(challenger)
            val scale = maxOf(baselineCeiling, challengerFloor)
            val margin = if (scale > 0.0) (challengerFloor - baselineCeiling) / scale else 0.0
            val magnitude = 10_000.0 * kotlin.math.abs(margin)
            val direction = if (margin >= 0.0) "Margin" else "Deficit"
            observe("SideProbe" + phase + direction + "BasisPoints", magnitude.toLong())
        }
    }

    private fun sideCandidate(
        candidates: List<LinearFractionalCoordinate>, baseline: Forecast?, hasChallenger: Boolean,
    ): LinearFractionalCoordinate? {
        val first = candidates.first()
        if (baseline == null && hasChallenger && history[first.first.id]?.missingSide(stamp) != null) return first
        var selected: LinearFractionalCoordinate? = null
        var selectedScore = baseline?.ceiling ?: 0.0
        for (index in 1 until minOf(candidates.size, MAX_CANDIDATES)) {
            if (!pay(8L)) return null
            val candidate = candidates[index]
            val entry = history[candidate.first.id] ?: continue
            if (entry.missingSide(stamp) == null) continue
            val fraction = fraction(candidate)
            if (!validFraction(fraction)) continue
            val estimate = score(entry.down.checked.gain * fraction, entry.up.checked.gain * (1.0 - fraction))
            if (estimate.isFinite() && estimate > selectedScore) {
                selected = candidate
                selectedScore = estimate
            }
        }
        return selected
    }

    private fun measureSide(
        candidates: List<LinearFractionalCoordinate>,
        baseline: Forecast?,
        hasChallenger: Boolean,
        probe: LinearSideProbe,
    ): LinearFractionalCoordinate? {
        val candidate = sideCandidate(candidates, baseline, hasChallenger) ?: return null
        val entry = checkNotNull(history[candidate.first.id])
        val selectedUpper = checkNotNull(entry.missingSide(stamp))
        val missing = entry.direction(selectedUpper)
        val gain = fundedProbe(MIN_PROBE_WORK_PER_CANDIDATE / 2L, ProbeKind.Side) { available, token, storage ->
            if (token()) return@fundedProbe null
            missing.attemptedCheckedStamp = missing.checked.stamp
            val result = probe(candidate, selectedUpper, available, token) { metrics ->
                storage.record(metrics)
                observeProbe(metrics)
                metrics.decline?.let { observe("ProbeDeclined" + it.name, 1L) }
            }
            result.takeUnless { token() }
        } ?: return null
        val distance = fraction(candidate).let { if (selectedUpper) it else 1.0 - it }
        val normalized = gain / distance
        if (!normalized.isFinite() || normalized < 0.0) return null
        observe("SideProbeSamples", 1L)
        if (!pay(8L, 64L)) return null
        val corroboration = missing.corroborate(normalized, stamp)
        if (corroboration != Corroboration.Accepted) {
            observe("SideProbe" + corroboration.name, 1L)
            return null
        }
        observe("SideProbeCorroborated", 1L)
        return candidate
    }

    private fun entry(coordinate: SourceCoordinate): History? {
        history[coordinate.id]?.let { return it }
        if (!pay(8L, 512L)) return null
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

    private fun retainFirstChild(candidate: LinearFractionalCoordinate, sample: LpProbeFirstChild): Boolean {
        val fraction = fraction(candidate)
        val gain = sample.gain / if (sample.upper) fraction else 1.0 - fraction
        if (!gain.isFinite() || gain < 0.0 || !pay(8L)) return false
        val direction = entry(candidate.first)?.direction(sample.upper) ?: return false
        if (direction.firstChildStamp == stamp) return false
        direction.checked.expire(stamp, HISTORY_AGE)
        direction.firstChildStamp = stamp
        direction.firstChildGain = gain
        observe("ProbeFirstChildRetained", 1L)
        return corroborateFirstChild(direction)
    }

    private fun corroborateFirstChild(direction: Direction): Boolean {
        if (!direction.eligibleFirstChild(stamp) || !pay(8L, 64L)) return false
        val result = direction.corroborateFirstChild()
        observe("ProbeFirstChild" + result.name, 1L)
        return result == Corroboration.Accepted
    }

    private class Measurement(
        val pairs: List<LpDirectionalGain>, private val checkedPairs: Int, val firstChild: LpProbeFirstChild? = null,
    ) {
        fun checked(index: Int): Boolean = (checkedPairs and (1 shl index)) != 0
    }

    private fun measure(
        candidates: List<LinearFractionalCoordinate>,
        probe: LinearDirectionalProbe,
        coldBootstrap: Boolean,
        singleChallenger: Boolean,
    ): Measurement? = fundedProbe(
        when {
            coldBootstrap -> MIN_PROBE_WORK_PER_CANDIDATE
            singleChallenger -> 2L * MIN_PROBE_WORK_PER_CANDIDATE
            else -> MIN_PROBE_WORK_PER_CANDIDATE * candidates.size
        },
        if (coldBootstrap) ProbeKind.ColdPair else ProbeKind.Pair,
        if (coldBootstrap) MIN_PROBE_WORK_PER_CANDIDATE else MAX_PROBE_WORK,
    ) { childAllowance, token, storage ->
        if (singleChallenger) {
            scopedChallengerAttempted = true
            observe("ProbeSingleCheckedChallengers", 1L)
        }
        val partial = ArrayList<LpDirectionalGain>(candidates.size)
        var charged = 0L
        var solveWork = 0L
        var completedChildren = 0
        var checkedPairs = 0
        var receipt = 0
        var stopAfterPair = false
        var decline: LpProbeDecline? = null
        var firstChild: LpProbeFirstChild? = null
        val probeStop = ExecutionControl { token() || stopAfterPair }
        val complete = probe(candidates, childAllowance, probeStop, 0) { metrics ->
            storage.record(metrics)
            trace?.let { record ->
                val kind = if (coldBootstrap) "ColdPair" else "Pair"
                recordProbeReceipt(record, "$kind${++receipt}Child${completedChildren + 1}", metrics)
            }
            observeDirectionalChild(metrics, "PairProbeChild" + (completedChildren + 1))
            completedChildren += metrics.completed
            charged += metrics.work
            solveWork += metrics.solveWork
            if (metrics.decline == LpProbeDecline.ALLOWANCE) firstChild = metrics.firstChild
            metrics.gainSample?.let {
                if (it.checked) {
                    val candidate = candidates[it.candidate]
                    val (coordinate, threshold) = candidate.floorSplit()
                    val prefix = "CheckedPairCoordinate${coordinate.id}_${threshold}_"
                    trace?.invoke(prefix + "DownGainBits", it.gain.down.toBits())
                    trace?.invoke(prefix + "UpGainBits", it.gain.up.toBits())
                    trace?.invoke(prefix + "ChargedWork", charged)
                    trace?.invoke(prefix + "CompletedChildren", completedChildren.toLong())
                    observe("ProbeExactComplementaryPairs", 1L)
                }
                if (it.candidate == partial.size) {
                    if (it.checked) checkedPairs = checkedPairs or (1 shl it.candidate)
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
        if (token()) return@fundedProbe null
        if (complete != null) return@fundedProbe Measurement(complete, checkedPairs)
        if (stopAfterPair) {
            // Another two-candidate batch would have the same fixed work grant.
            if (coldBootstrap) coldBootstrapAvailable = false else twoCandidateProbeAvailable = false
            return@fundedProbe Measurement(partial, checkedPairs)
        }
        if (decline == LpProbeDecline.ALLOWANCE && coldBootstrap) {
            coldBootstrapAvailable = false
            observe("ProbeColdBootstrapRetired", 1L)
        } else if (decline == LpProbeDecline.ALLOWANCE && partial.isEmpty()) {
            probeAvailable = false
            if (completedChildren == 0) retiredFirstChildWork = minOf(charged, childAllowance)
            observe("ProbesRetired", 1L)
        }
        when (decline) {
            LpProbeDecline.ALLOWANCE -> {
                val sample = firstChild?.takeIf { it.candidate == partial.size }
                if (sample == null && partial.isEmpty()) null else Measurement(partial, checkedPairs, sample)
            }
            LpProbeDecline.CHILD -> partial.takeIf { it.isNotEmpty() }?.let { Measurement(it, checkedPairs) }
            else -> null
        }
    }

    private fun recordProbeReceipt(record: (String, Long) -> Unit, prefix: String, metrics: LpProbeMetrics) {
        record(prefix + "PreparationWork", metrics.preparationWork)
        record(prefix + "SolveWork", metrics.solveWork)
        record(prefix + "Completed", metrics.completed.toLong())
        metrics.parentValues?.let {
            record(prefix + "ParentCacheAvailable", if (it.cacheAvailable) 1L else 0L)
            record(prefix + "ParentBasicCandidates", it.basicCandidates.toLong())
            record(prefix + "ParentPricedCandidates", it.pricedCandidates.toLong())
            record(prefix + "ParentDisplacedCandidates", it.displacedCandidates.toLong())
            record(prefix + "ParentPricedBasics", it.pricedBasics.toLong())
            record(prefix + "ParentBasisSolveWork", it.basisSolveWork)
            record(prefix + "ParentValueCaptureWork", it.captureWork)
        }
        metrics.preflight?.let {
            record(prefix + "Offered", it.offeredWork)
            record(prefix + "Workspace", it.workspaceWork)
            record(prefix + "Scaling", it.scalarWork)
            record(prefix + "FactorCopy", it.factorCopyWork)
            record(prefix + "SiblingProjectionFloor", it.siblingProjectionFloor)
            record(prefix + "RemainingChildren", it.remainingChildren.toLong())
            record(prefix + "UpperBoundSide", if (it.upper) 1L else 0L)
            record(prefix + "CheckpointAdmissionWork", it.checkpointAdmissionWork)
            it.stop?.let { stop -> record(prefix + "Preflight" + stop.name, 1L) }
        }
        metrics.numerical?.let {
            record(prefix + "SolveAllowance", it.workAllowance)
            record(prefix + "Pivots", it.pivots.toLong())
            record(prefix + "BasisBuild", it.basisBuildWork)
            for ((operation, work) in it.basisSolveWork) record(prefix + operation.name + "Work", work)
            if (it.parentValues) record(prefix + "ParentValuesRestored", 1L)
            if (it.parentPrices) record(prefix + "ParentPricesRestored", 1L)
            record(prefix + "PriceStorageRequested", it.pricingWork.storageRequested)
            record(prefix + "PriceStoragePaid", it.pricingWork.storagePaid)
            record(prefix + "EnteringFtranRequested", it.pricingWork.enteringFtranRequested)
            record(prefix + "RefusedWork", it.pricingWork.refusedWork)
            record(prefix + "FundedPivotalWork", it.pricingWork.fundedPivotalWork)
            record(prefix + "FundedEnteringWork", it.pricingWork.fundedEnteringWork)
            record(prefix + "LastDualLoopWork", it.pricingWork.dualLoopWork)
            record(prefix + "LastBeforeSpikeWork", it.pricingWork.beforeSpikeWork)
            record(prefix + "CheckpointStoppedWork", it.pricingWork.checkpointStoppedWork)
            record(prefix + "CheckpointSnapshotWork", it.pricingWork.checkpointSnapshotWork)
            it.pricingWork.refusedBasisOperation?.let { operation ->
                record(prefix + "Refused" + operation.name, it.pricingWork.refusedWork)
            }
            it.pricingWork.storagePivot?.let { pivot -> record(prefix + "PriceStorageAfterPivots", pivot.toLong()) }
            it.termination?.let { reason -> record(prefix + reason.name, 1L) }
        }
        record(prefix + "CheckpointTarget", metrics.checkpointTarget)
        if (metrics.checkpointWork > 0) record(prefix + "CheckpointWork", metrics.checkpointWork)
        metrics.fixedPointCheckpoint?.let {
            record(prefix + "FixedPointCheckpoint" + it.outcome, it.work)
            it.checkedMinimizingBound?.let { value -> record(prefix + "FixedPointPaidBound_$value", 1L) }
            it.integerTrace?.let { trace ->
                record(prefix + "CheckpointRoundingStart", trace.roundingStart)
                record(prefix + "CheckpointRepairStart", trace.repairStart)
                record(prefix + "CheckpointRhsStart", trace.rhsStart)
                record(prefix + "CheckpointColumnsStart", trace.columnsStart)
                record(prefix + "CheckpointResultStart", trace.resultStart)
                record(prefix + "CheckpointReadRhsRows", trace.readRhsRows)
                record(prefix + "CheckpointNonzeroRhsMultipliers", trace.nonzeroRhsMultipliers)
            }
        }
        metrics.rationalCheckpoint?.let {
            record(prefix + "RationalCheckpoint" + it.outcome, it.work)
            it.checkedMinimizingBound?.let { value -> record(prefix + "RationalPaidBound_$value", 1L) }
            if (it.basisWork > 0L) record(prefix + "RationalCheckpointBasisWork", it.basisWork)
            it.reconstruction?.let { reconstruction ->
                record(prefix + "RationalCheckpointAllocation", reconstruction.allocation)
                record(prefix + "RationalCheckpointPhase" + reconstruction.phase.name, reconstruction.work)
                record(prefix + "RationalCheckpointChecks", reconstruction.dualChecks.toLong())
                record(prefix + "RationalCheckpointRestarts", reconstruction.verificationRestarts.toLong())
                if (reconstruction.parentMatrixReused) record(prefix + "RationalCheckpointParentMatrixReused", 1L)
                if (reconstruction.matrixScaleReused) record(prefix + "RationalCheckpointMatrixScaleReused", 1L)
                if (reconstruction.wideProbeColumns > 0) {
                    record(prefix + "RationalCheckpointWideProbeColumns", reconstruction.wideProbeColumns.toLong())
                }
            }
        }
        metrics.decline?.let { record(prefix + "Declined" + it.name, 1L) }
    }

    private fun measureReference(baseline: LinearFractionalCoordinate, probe: LinearDirectionalProbe): Forecast? {
        // A reference comparison must measure both children from the same scoped parent.
        val minimumWork = maxOf(MIN_PROBE_WORK_PER_CANDIDATE, ADMISSION_WORK + 2L * retiredFirstChildWork)
        return fundedProbe(minimumWork, ProbeKind.Reference) { available, token, storage ->
            var completedChildren = 0
            val gain = probe(listOf(baseline), available, token, REFERENCE_ROUNDOFF_ULPS) { metrics ->
                storage.record(metrics)
                val stage = if (completedChildren == 0) "ReferenceProbeFirst" else "ReferenceProbeSecond"
                observeDirectionalChild(metrics, stage)
                metrics.decline?.let { observe("ReferenceProbeDeclined" + it.name, 1L) }
                completedChildren += metrics.completed
            }?.singleOrNull() ?: return@fundedProbe null
            if (token() || gain.down < 0.0 || gain.up < 0.0) return@fundedProbe null
            val value = score(gain.down, gain.up)
            if (!value.isFinite()) return@fundedProbe null
            observe("ReferenceProbeCompleted", 1L)
            Forecast(value, value)
        }
    }

    private fun observeDirectionalChild(metrics: LpProbeMetrics, stage: String) {
        observeProbe(metrics)
        if (metrics.work > 0L) observe(stage + "Work", metrics.work)
        if (metrics.preparationWork > 0L) observe(stage + "PreparationWork", metrics.preparationWork)
        if (metrics.solveWork > 0L) observe(stage + "SolveWork", metrics.solveWork)
        if (metrics.completed > 0) observe(stage + "Completed", metrics.completed.toLong())
        metrics.preflight?.let { preflight ->
            observe(stage + "PreflightOfferedWork", preflight.offeredWork)
            observe(stage + "PreflightWorkspaceWork", preflight.workspaceWork)
            observe(stage + "PreflightScalarWork", preflight.scalarWork)
            observe(stage + "PreflightFactorCopyWork", preflight.factorCopyWork)
            observe(stage + "PreflightFactorCopyEntries", preflight.factorCopyEntries)
            preflight.stop?.let { observe(stage + "Preparation" + it.name, 1L) }
        }
        metrics.childFailure?.let { observe(stage + "Failure" + it.name, 1L) }
        if (metrics.rejectedGainUlps > 0L) observe(stage + "RejectedGainUlps", metrics.rejectedGainUlps)
        if (metrics.roundoffGain) observe(stage + "RoundoffGain", 1L)
        metrics.numerical?.let {
            observe(stage + "NumericalWorkAllowance", it.workAllowance)
            observe(stage + "NumericalBasisBuildWork", it.basisBuildWork)
            observe(stage + "Pivots", it.pivots.toLong())
            observe(stage + "Termination" + (it.termination?.name ?: "Unreported"), 1L)
        }
        metrics.decline?.let {
            observe(stage + "Declined" + it.name, 1L)
            if (metrics.numerical == null) observe(stage + "DeclinedWithoutNumericalStatus", 1L)
        }
    }

    private fun <T> fundedProbe(
        minimumWork: Long,
        kind: ProbeKind,
        cap: Long = MAX_LOCAL_PROBE_WORK,
        run: (Long, ExecutionControl, ProbeStorage) -> T?,
    ): T? {
        if (probeBatches >= MAX_PROBE_BATCHES || !budget.optionalOperationAvailable || cancellation()) return null
        val allocationCapacity = funding.remainingAllocation / PROBE_BYTES_PER_WORK / 8L
        val ordinaryWork = funding.spent - probeWork - policyWork
        val credit = ordinaryWork / WORK_PER_PROBE_CREDIT - probeWork
        val allowance = minOf(cap, funding.availableWork / 8L, allocationCapacity, credit)
        trace?.invoke(kind.name + "Offered", allowance)
        trace?.invoke(kind.name + "Minimum", minimumWork)
        trace?.invoke(kind.name + "Credit", credit)
        if (allowance < minimumWork) {
            if (kind == ProbeKind.Reference && allowance >= MIN_PROBE_WORK_PER_CANDIDATE) {
                observe("ReferenceProbeDeferredByCost", 1L)
            }
            return null
        }
        if (!pay(8L)) return null
        val grant = if (kind == ProbeKind.ColdPair) minOf(allowance, COLD_PROBE_WORK_LIMIT) else allowance
        trace?.invoke(kind.name + "Grant", grant)
        val allocation = grant * PROBE_BYTES_PER_WORK
        return funding.withAllocationReservation(allocation) { settle ->
            runReservedProbe(grant, allocation, kind, settle, run)
        }
    }

    private fun <T> runReservedProbe(
        allowance: Long,
        allocation: Long,
        kind: ProbeKind,
        settle: (Long) -> Unit,
        run: (Long, ExecutionControl, ProbeStorage) -> T?,
    ): T? {
        probeBatches++
        trace?.invoke(kind.name + "Admitted", 1L)
        observe("ProbeBatches", 1L)
        when (kind) {
            ProbeKind.ColdPair, ProbeKind.Pair -> Unit
            ProbeKind.Side -> {
                observe("SideProbeBatches", 1L)
                observe("SideProbeOfferedWork", allowance)
            }
            ProbeKind.Reference -> {
                referenceProbeUsed = true
                observe("ReferenceProbeBatches", 1L)
                observe("ReferenceProbeOfferedWork", allowance)
            }
        }
        observe("ProbeAllocationReserved", allocation)
        val storage = ProbeStorage()
        val before = funding.spent
        try {
            val result = budget.runPairing(emptyList(), 0, cancellation) { token ->
                budget.observe(preparation = ADMISSION_WORK)
                observe("ProbeWork", ADMISSION_WORK)
                run(allowance - ADMISSION_WORK, token, storage)
            }
            val charged = storage.settledBytes(funding.spent - before, allocation)
            settle(charged)
            observe("ProbeAllocation", charged)
            return result
        } finally {
            val charged = funding.spent - before
            probeWork += charged
            observe("ProbeCharged" + kind.name, charged)
        }
    }

    private class ProbeStorage {
        private var meteredWork = 0L
        private var meteredBytes = 0L

        fun record(metrics: LpProbeMetrics) {
            meteredWork += minOf(metrics.allocationMeasuredWork, Long.MAX_VALUE - meteredWork)
            meteredBytes += minOf(metrics.measuredAllocation, Long.MAX_VALUE - meteredBytes)
        }

        fun settledBytes(work: Long, reservation: Long): Long {
            val exactBytes = minOf(meteredBytes, reservation)
            val unmeteredWork = (work - meteredWork).coerceAtLeast(0L)
            val modeledBytes = minOf(unmeteredWork, reservation / PROBE_BYTES_PER_WORK) * PROBE_BYTES_PER_WORK
            return exactBytes + minOf(modeledBytes, reservation - exactBytes)
        }
    }

    private fun observeProbe(metrics: LpProbeMetrics) {
        budget.observe(preparation = metrics.preparationWork, floatWork = metrics.solveWork)
        observe("ProbeWork", metrics.work)
        observe("ProbeChildren", metrics.completed.toLong())
        if (metrics.checkpointWork > 0L) observe("ProbeCheckpointWork", metrics.checkpointWork)
        if (metrics.checkpointGain) observe("ProbeCheckedCheckpoints", 1L)
        if (metrics.checkpointTarget > 0L) {
            observe("ProbeCheckpointTarget", metrics.checkpointTarget)
            observe("ProbeCheckpointPivots", metrics.numerical?.pivots?.toLong() ?: 0L)
        }
        metrics.fixedPointCheckpoint?.let {
            observe("ProbeCheckpointFixed" + it.outcome, 1L)
            observe("ProbeCheckpointFixedWork", it.work)
        }
        metrics.rationalCheckpoint?.let {
            observe("ProbeCheckpointRational" + it.outcome, 1L)
            observe("ProbeCheckpointRationalWork", it.work)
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
        val downFloor = down.gain * fraction
        val downCeiling = down.ceiling * fraction
        val upFloor = up.gain * (1.0 - fraction)
        val upCeiling = up.ceiling * (1.0 - fraction)
        val minGain = score(downFloor, upFloor)
        val maxGain = score(downCeiling, upCeiling)
        if (!minGain.isFinite() || !maxGain.isFinite()) return null
        val downWork = entry.down.checkedWork
        val upWork = entry.up.checkedWork
        downWork.expire(stamp, HISTORY_AGE)
        upWork.expire(stamp, HISTORY_AGE)
        if (down === entry.down.checked && up === entry.up.checked && downWork.stable && upWork.stable) {
            return Forecast(minGain, maxGain,
                rateFloor = score(downFloor / downWork.ceiling, upFloor / upWork.ceiling),
                rateCeiling = score(downCeiling / downWork.gain, upCeiling / upWork.gain),
                coldCandidate = downFloor > 0.0 && upFloor > 0.0)
        }
        return Forecast(minGain, maxGain, entry.down.usesFirstChild(down) || entry.up.usesFirstChild(up))
    }

    private fun score(down: Double, up: Double): Double = minOf(down, up) + maxOf(down, up) / 12.0

    private fun fraction(candidate: LinearFractionalCoordinate): Double =
        (candidate.second - candidate.floorSplit().second).toDouble()

    private fun hasCheckedHistory(candidate: LinearFractionalCoordinate): Boolean =
        history[candidate.first.id]?.hasFreshCheckedHistory(stamp) == true

    private fun validFraction(fraction: Double): Boolean =
        fraction > DISTANCE_TOLERANCE && fraction < 1.0 - DISTANCE_TOLERANCE
}
