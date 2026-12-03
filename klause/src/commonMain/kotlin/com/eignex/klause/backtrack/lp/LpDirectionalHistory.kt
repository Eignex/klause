package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.sqrt

internal class LpDirectionalHistory(
    private val observe: (String) -> Unit,
    private val maxAge: Long = 256L,
    private val charge: (Long) -> Unit = {},
    private val pairSiblings: Boolean = false,
    private val onRepeatedPair: ((VarRef, Double, SiblingForecast) -> Unit)? = null,
) {
    private class Direction {
        var count = 0
        var latest = 0.0
        var previous = 0.0
        var stamp = 0L
        var previousStamp = 0L

        val gain: Double get() = if (count >= RELIABILITY) minOf(latest, previous) else latest

        val stable: Boolean get() = count >= RELIABILITY && maxOf(latest, previous) <= minOf(latest, previous) * 2.0
    }

    private class Gains(val variable: VarRef, val down: Direction = Direction(), val up: Direction = Direction()) {
        var indexed = false
    }
    private class Parent(val objective: Double, val variable: VarRef, val value: Double) {
        var firstGain = Double.NaN
        var firstStamp = -1L
        var firstUp = false
        var paired = false
    }

    private class SiblingPair(val down: Double, val up: Double, val stamp: Long)
    private class PairedGains(var latest: SiblingPair, var previous: SiblingPair? = null)
    private class Pending(val parent: Parent, val up: Boolean, val distance: Double, val depth: Int)

    private val gains = HashMap<VarRef, Gains>()
    private val pairedGains = if (pairSiblings) MutableIntObjectMap<PairedGains>() else null
    private var candidates: Array<VarRef?>? = null
    private var candidateCount = 0
    private var generation = 0L
    private var parents: Array<Parent?>? = null
    private var parentCount = 0
    private var parentLimit = 0
    private var pending: Pending? = null
    private var stamp = 0L
    private var depth = 0
    private var objective = Double.NaN
    private var reliableStamp = -1L
    private var valueStamp = -1L
    private var collectionStamp = -1L
    private var observed = false

    fun beginNode(level: Int) {
        stamp++
        depth = level
        objective = Double.NaN
        if (pending?.depth != level) pending = null
    }

    val retainedEntries: Int get() = gains.size + (pairedGains?.size ?: 0) + parentCount

    val hasReliableHistory: Boolean get() = reliableStamp >= 0L && stamp - reliableStamp <= maxAge

    val hasValueHistory: Boolean get() = valueStamp >= 0L && stamp - valueStamp <= maxAge

    val hasCollectionHistory: Boolean get() = collectionStamp >= 0L && stamp - collectionStamp <= maxAge

    val hasObservations: Boolean get() = observed

    fun clear(report: Boolean = true) {
        generation++
        val retainedCandidates = candidateCount
        candidates = null
        candidateCount = 0
        charge(gains.size.toLong() + retainedCandidates + (pairedGains?.size ?: 0))
        gains.clear()
        pairedGains?.clear()
        trimParents(0)
        pending = null
        objective = Double.NaN
        reliableStamp = -1L
        valueStamp = -1L
        collectionStamp = -1L
        observed = false
        if (report) observe("RESET")
    }

    fun record(value: Double) {
        objective = value
        val child = pending ?: return
        pending = null
        val gain = value - child.parent.objective
        val normalized = gain / child.distance
        if (!gain.isFinite() || gain < 0.0 || !normalized.isFinite()) {
            observe("UNUSABLE")
            return
        }
        if (pairSiblings) {
            recordSibling(child, normalized)
            return
        }
        val history = gains.getOrPut(child.parent.variable) { Gains(child.parent.variable) }
        expire(history.down)
        expire(history.up)
        val direction = if (child.up) history.up else history.down
        direction.previous = direction.latest
        direction.previousStamp = direction.stamp
        direction.latest = normalized
        direction.count = minOf(direction.count + 1, RELIABILITY)
        direction.stamp = stamp
        observed = true
        if (history.down.count > 0 && history.up.count > 0 && history.down.count != history.up.count) {
            val majority = if (history.down.count > history.up.count) history.down else history.up
            val minority = if (majority === history.down) history.up else history.down
            if (majority.stable && majority.gain > 0.0) {
                collectionStamp = maxOf(collectionStamp, minOf(majority.previousStamp, minority.stamp))
            }
        }
        if (history.down.count >= RELIABILITY && history.up.count >= RELIABILITY) {
            if (history.down.stable && history.up.stable) {
                val pairStamp = minOf(history.down.previousStamp, history.up.previousStamp)
                if (history.down.gain > 0.0 || history.up.gain > 0.0) valueStamp = maxOf(valueStamp, pairStamp)
                if (history.down.gain > 0.0 && history.up.gain > 0.0) {
                    reliableStamp = maxOf(reliableStamp, pairStamp)
                    index(history)
                }
            } else observe("UNSTABLE")
        }
        observe(if (child.up) "UP" else "DOWN")
    }

    private fun recordSibling(child: Pending, gain: Double) {
        val parent = child.parent
        val version = generation
        charge(2L)
        if (version != generation || parent.paired) return
        if (!parent.firstGain.isFinite()) {
            parent.firstGain = gain
            parent.firstStamp = stamp
            parent.firstUp = child.up
            return
        }
        if (parent.firstUp == child.up) return
        parent.paired = true
        if (stamp - parent.firstStamp > maxAge) return
        charge(6L)
        if (version != generation) return
        val down = if (child.up) parent.firstGain else gain
        val up = if (child.up) gain else parent.firstGain
        val pair = SiblingPair(down, up, parent.firstStamp)
        val samples = checkNotNull(pairedGains)
        val previous = samples[parent.variable.varId]
        if (previous == null) {
            samples.put(parent.variable.varId, PairedGains(pair))
        } else {
            val prior = previous.latest
            previous.previous = prior
            previous.latest = pair
            val oldest = minOf(prior.stamp, pair.stamp)
            if (stamp - oldest <= maxAge) {
                valueStamp = maxOf(valueStamp, oldest)
                observe("PASSIVE_SIBLING_PAIR_READY")
            }
        }
        observed = true
        observe("PASSIVE_SIBLING_PAIR")
    }

    private fun index(history: Gains) {
        if (history.indexed || candidateCount >= MAX_CANDIDATES) return
        val version = generation
        var entries = candidates
        if (entries == null || candidateCount == entries.size) {
            val capacity = minOf(MAX_CANDIDATES, maxOf(16, candidateCount * 2))
            charge(capacity.toLong() + candidateCount)
            if (generation != version) return
            val replacement = arrayOfNulls<VarRef>(capacity)
            entries?.copyInto(replacement, endIndex = candidateCount)
            entries = replacement
            candidates = replacement
        }
        charge(1L)
        if (generation != version) return
        entries[candidateCount++] = history.variable
        history.indexed = true
    }

    fun forEachCandidate(current: () -> Boolean, visit: (VarRef) -> Unit) {
        val entries = candidates ?: return
        val count = candidateCount
        val version = generation
        for (index in 0 until count) {
            charge(1L)
            if (version != generation || !current()) return
            visit(checkNotNull(entries[index]))
        }
    }

    fun branch(variable: VarRef, value: Double) {
        charge(8L)
        trimParents(depth)
        if (depth !in 0 until MAX_DEPTH || !objective.isFinite() || !value.isFinite() ||
            pairSiblings && variable !is VarRef.IntVar
        ) return
        val fraction = value - floor(value)
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) return
        val records = parents ?: run {
            charge(MAX_DEPTH.toLong())
            arrayOfNulls<Parent>(MAX_DEPTH).also { parents = it }
        }
        records[depth] = Parent(objective, variable, value)
        parentCount++
        parentLimit = depth + 1
    }

    private fun trimParents(firstRemoved: Int) {
        charge(1L)
        if (firstRemoved >= parentLimit) return
        val records = parents ?: return
        val start = firstRemoved.coerceAtLeast(0)
        charge((parentLimit - start).toLong())
        for (index in start until parentLimit) {
            if (records[index] != null) {
                records[index] = null
                parentCount--
            }
        }
        parentLimit = start
    }

    fun commit(decision: SearchDecision, level: Int) {
        charge(8L)
        trimParents(level)
        pending = null
        val parent = parents?.getOrNull(level - 1) ?: return
        val floor = floor(parent.value)
        val up = when (decision) {
            is SearchDecision.Bool -> {
                if (parent.variable != VarRef.Bool(decision.literal ushr 1)) return
                decision.literal and 1 == 0
            }
            is SearchDecision.IntAtMost -> {
                if (parent.variable != VarRef.IntVar(decision.variable) || decision.upper.toDouble() != floor) return
                false
            }
            is SearchDecision.IntAtLeast -> {
                if (parent.variable != VarRef.IntVar(decision.variable) ||
                    decision.lower.toDouble() != floor + 1.0
                ) return
                true
            }
            else -> return
        }
        val distance = if (up) floor + 1.0 - parent.value else parent.value - floor
        if (distance <= DISTANCE_TOL || distance >= 1.0 - DISTANCE_TOL) return
        pending = Pending(parent, up, distance, level)
    }

    fun infeasible() {
        if (pending != null) observe("INFEASIBLE")
        pending = null
    }

    fun finishNode() {
        if (pending != null) observe("MISSING")
        pending = null
    }

    fun score(variable: VarRef, value: Double): Double = estimate(variable, value)
        .takeIf { it > 0.0 } ?: Double.NaN

    fun estimate(variable: VarRef, value: Double): Double {
        val history = reliable(variable, value) ?: return Double.NaN
        val downGain = history.down.gain
        val upGain = history.up.gain
        if (downGain == 0.0 || upGain == 0.0) return 0.0
        charge(2L)
        val fraction = value - floor(value)
        val downRoot = sqrt(downGain) * sqrt(fraction)
        val upRoot = sqrt(upGain) * sqrt(1.0 - fraction)
        val score = downRoot * upRoot
        return score.takeIf { it.isFinite() && it > 0.0 } ?: Double.NaN
    }

    fun preferGainDirection(variable: VarRef, value: Double, cutoff: Double = Double.POSITIVE_INFINITY): Boolean? {
        val history = reliable(variable, value) ?: return null
        val fraction = value - floor(value)
        val down = history.down.gain * fraction
        val up = history.up.gain * (1.0 - fraction)
        if (!down.isFinite() || !up.isFinite() || abs(down - up) <= 1e-9 * maxOf(1.0, down, up)) return null
        val gap = cutoff - objective
        if (gap.isNaN() || gap <= 0.0) return null
        val preferHighGain = maxOf(down, up) >= gap
        return if (preferHighGain) up > down else up < down
    }

    fun preferPairedUpperChild(variable: VarRef, value: Double, cutoff: Double): Boolean {
        if (variable !is VarRef.IntVar) return false
        val fraction = value - floor(value)
        val gap = cutoff - objective
        if (!gap.isFinite() || gap <= 0.0 || fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL ||
            !fraction.isFinite()
        ) return false
        charge(3L)
        val samples = pairedGains?.get(variable.varId) ?: return false
        val previous = samples.previous ?: return false
        val latest = samples.latest
        if (!favorsUpper(latest, fraction, gap) || !favorsUpper(previous, fraction, gap)) return false
        charge(8L)
        if (sameSiblingGain(latest.down, previous.down) || sameSiblingGain(latest.up, previous.up)) {
            observe("PASSIVE_SIBLING_PAIR_REPEAT")
            if (onRepeatedPair != null) {
                traceSiblingForecast(variable, value)?.let { onRepeatedPair.invoke(variable, value, it) }
            }
            return false
        }
        return true
    }

    private fun sameSiblingGain(first: Double, second: Double): Boolean =
        abs(first - second) <= 1e-9 * maxOf(1.0, first, second)

    data class SiblingForecast(
        val parent: Double,
        val recentDown: Double,
        val recentUp: Double,
        val recentAge: Long,
        val priorDown: Double,
        val priorUp: Double,
        val priorAge: Long,
    )

    fun traceSiblingForecast(variable: VarRef, value: Double): SiblingForecast? {
        if (variable !is VarRef.IntVar) return null
        val pair = pairedGains?.get(variable.varId) ?: return null
        val prior = pair.previous ?: return null
        val recent = pair.latest
        val fraction = value - floor(value)
        return SiblingForecast(objective, recent.down * fraction, recent.up * (1.0 - fraction), stamp - recent.stamp,
            prior.down * fraction, prior.up * (1.0 - fraction), stamp - prior.stamp)
    }

    private fun favorsUpper(pair: SiblingPair, fraction: Double, gap: Double): Boolean {
        if (stamp - pair.stamp > maxAge) return false
        charge(4L)
        val down = pair.down * fraction
        val up = pair.up * (1.0 - fraction)
        val tolerance = 1e-9 * maxOf(1.0, gap)
        return gap - down > tolerance && down - up > tolerance
    }

    private fun reliable(variable: VarRef, value: Double): Gains? {
        if (!value.isFinite() || (variable is VarRef.Bool && value !in 0.0..1.0)) return null
        val history = gains[variable] ?: return null
        expire(history.down)
        expire(history.up)
        if (!history.down.stable || !history.up.stable) return null
        val fraction = value - floor(value)
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) return null
        return history
    }

    fun preferUnderObservedDirection(variable: VarRef, value: Double): Boolean? {
        if (!value.isFinite() || (variable is VarRef.Bool && value !in 0.0..1.0)) return null
        val history = gains[variable] ?: return null
        expire(history.down)
        expire(history.up)
        val fraction = value - floor(value)
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) return null
        if (history.down.count == 0 || history.up.count == 0) return null
        if (history.down.count >= RELIABILITY && history.up.count >= RELIABILITY) return null
        if (history.down.count == history.up.count) return null
        val sampledDirection = if (history.up.count < history.down.count) history.down else history.up
        if (!sampledDirection.stable) return null
        if (sampledDirection.gain <= 0.0) {
            observe("PASSIVE_COLLECTION_ZERO_GAIN")
            return null
        }
        return history.up.count < history.down.count
    }

    private fun expire(direction: Direction) {
        if (direction.count > 0 && stamp - direction.stamp > maxAge) {
            direction.count = 0
            direction.latest = 0.0
            direction.previous = 0.0
            observe("EXPIRED")
        } else if (direction.count >= RELIABILITY && stamp - direction.previousStamp > maxAge) {
            direction.count = 1
            direction.previous = 0.0
            observe("EXPIRED")
        }
    }

    private companion object {
        const val MAX_DEPTH = 128
        const val MAX_CANDIDATES = 8192
        const val RELIABILITY = 2
        const val DISTANCE_TOL = 1e-6
    }
}
