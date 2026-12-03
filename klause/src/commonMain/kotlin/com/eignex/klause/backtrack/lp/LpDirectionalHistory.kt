package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.sqrt

internal class LpDirectionalHistory(
    private val observe: (String) -> Unit,
    private val maxAge: Long = 256L,
    private val charge: (Long) -> Unit = {},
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
    private class Parent(val objective: Double, val variable: VarRef, val value: Double, val split: Double)
    private class Pending(val parent: Parent, val up: Boolean, val distance: Double, val depth: Int)

    private var gains = HashMap<VarRef, Gains>()
    private var restartReferences: HashMap<VarRef, Gains>? = null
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

    val retainedEntries: Int get() = gains.size + parentCount

    val hasReliableHistory: Boolean get() = reliableStamp >= 0L && stamp - reliableStamp <= maxAge

    val hasValueHistory: Boolean get() = valueStamp >= 0L && stamp - valueStamp <= maxAge

    val hasCollectionHistory: Boolean get() = collectionStamp >= 0L && stamp - collectionStamp <= maxAge

    val hasObservations: Boolean get() = observed

    fun clear(report: Boolean = true, retainReferences: Boolean = false) {
        generation++
        val retainedCandidates = candidateCount
        candidates = null
        candidateCount = 0
        val prior = restartReferences
        val discardedGains = if (retainReferences) 0 else gains.size
        charge(1L + retainedCandidates + discardedGains + (prior?.size ?: 0))
        if (retainReferences) {
            prior?.clear()
            restartReferences = gains
            gains = prior ?: HashMap()
        } else {
            gains.clear()
            prior?.clear()
            restartReferences = null
        }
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
        trimParents(depth)
        if (depth !in 0 until MAX_DEPTH || !objective.isFinite() || !value.isFinite()) {
            charge(3L)
            return
        }
        val split = floor(value)
        val fraction = value - split
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) {
            charge(5L)
            return
        }
        charge(8L)
        val records = parents ?: run {
            charge(MAX_DEPTH.toLong())
            arrayOfNulls<Parent>(MAX_DEPTH).also { parents = it }
        }
        records[depth] = Parent(objective, variable, value, split)
        parentCount++
        parentLimit = depth + 1
    }

    private fun trimParents(firstRemoved: Int) {
        if (firstRemoved >= parentLimit) return
        val records = parents ?: return
        val start = firstRemoved.coerceAtLeast(0)
        charge(1L + parentLimit - start)
        for (index in start until parentLimit) {
            if (records[index] != null) {
                records[index] = null
                parentCount--
            }
        }
        parentLimit = start
    }

    fun commit(decision: SearchDecision, level: Int) {
        if (parentLimit == 0) {
            charge(2L)
            pending = null
            return
        }
        trimParents(level)
        pending = null
        val parent = parents?.getOrNull(level - 1) ?: run {
            charge(3L)
            return
        }
        charge(7L)
        val variable = parent.variable
        val up = when (decision) {
            is SearchDecision.Bool -> {
                if (variable !is VarRef.Bool || variable.varId != (decision.literal ushr 1)) return
                decision.literal and 1 == 0
            }
            is SearchDecision.IntAtMost -> {
                if (variable !is VarRef.IntVar || variable.varId != decision.variable ||
                    decision.upper.toDouble() != parent.split
                ) return
                false
            }
            is SearchDecision.IntAtLeast -> {
                if (variable !is VarRef.IntVar || variable.varId != decision.variable ||
                    decision.lower.toDouble() != parent.split + 1.0
                ) return
                true
            }
            else -> return
        }
        val distance = if (up) parent.split + 1.0 - parent.value else parent.value - parent.split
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
        return projectedScore(value, history.down.gain, history.up.gain)
    }

    fun upperEstimate(variable: VarRef, value: Double): Double {
        val history = referenceGains(variable, value, reportRetained = true) ?: return Double.NaN
        return projectedScore(value, maxOf(history.down.latest, history.down.previous),
            maxOf(history.up.latest, history.up.previous))
    }

    class ChildGainFloor(val weaker: Double, val stronger: Double, val strictWeakGain: Boolean)

    fun cutoffGap(cutoff: Double): Double = cutoff - objective

    fun childGainFloor(variable: VarRef, value: Double, gap: Double): ChildGainFloor? {
        val history = referenceGains(variable, value) ?: return null
        charge(12L)
        val fraction = value - floor(value)
        val downLower = history.down.gain * fraction
        val upLower = history.up.gain * (1.0 - fraction)
        if (minOf(downLower, upLower) >= gap) return null
        val downUpper = maxOf(history.down.latest, history.down.previous) * fraction
        val upUpper = maxOf(history.up.latest, history.up.previous) * (1.0 - fraction)
        val weaker = minOf(downUpper, upUpper)
        return if (maxOf(downLower, upLower) >= gap && weaker < gap) {
            ChildGainFloor(weaker, 0.0, strictWeakGain = true)
        } else {
            ChildGainFloor(weaker, maxOf(downUpper, upUpper), strictWeakGain = false)
        }
    }

    fun meetsChildGainFloor(variable: VarRef, value: Double, gainFloor: ChildGainFloor): Boolean {
        val history = reliable(variable, value) ?: return false
        charge(8L)
        val fraction = value - floor(value)
        val down = history.down.gain * fraction
        val up = history.up.gain * (1.0 - fraction)
        val weaker = minOf(down, up)
        return if (gainFloor.strictWeakGain) weaker > gainFloor.weaker
        else weaker >= gainFloor.weaker && maxOf(down, up) >= gainFloor.stronger
    }

    private fun projectedScore(value: Double, downGain: Double, upGain: Double): Double {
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

    private fun referenceGains(variable: VarRef, value: Double, reportRetained: Boolean = false): Gains? {
        reliable(variable, value)?.let { return it }
        if (restartReferences.isNullOrEmpty() || !value.isFinite() || (variable is VarRef.Bool && value !in 0.0..1.0))
            return null
        val fraction = value - floor(value)
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) return null
        charge(1L)
        val prior = restartReferences?.get(variable) ?: return null
        expire(prior.down)
        expire(prior.up)
        if (!prior.down.stable || !prior.up.stable) return null
        val current = gains[variable]
        if (current != null) {
            charge(2L)
            if (!current.down.within(prior.down) || !current.up.within(prior.up)) return null
        }
        if (reportRetained) observe("PASSIVE_VARIABLE_RESTART_REFERENCE_USED")
        return prior
    }

    private fun Direction.within(prior: Direction): Boolean {
        if (count == 0) return true
        val interval = prior.gain..maxOf(prior.latest, prior.previous)
        return latest in interval && (count < RELIABILITY || previous in interval)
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
