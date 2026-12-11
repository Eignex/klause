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
    private val remainsFresh: (Long, Boolean) -> Boolean = { _, recent -> recent },
) {
    private class Direction {
        var count = 0
        var latest = 0.0
        var previous = 0.0
        var stamp = 0L
        var previousStamp = 0L
        var latestScope: Any? = null
        var previousScope: Any? = null

        fun saw(scope: Any): Boolean =
            (count > 0 && latestScope === scope) || (count >= RELIABILITY && previousScope === scope)

        val gain: Double get() = if (count >= RELIABILITY) minOf(latest, previous) else latest

        val stable: Boolean get() = count >= RELIABILITY && maxOf(latest, previous) <= minOf(latest, previous) * 2.0
    }

    private class Gains(val variable: VarRef, val down: Direction = Direction(), val up: Direction = Direction()) {
        var indexed = false
    }
    private class Parent(val objective: Double, val variable: VarRef, val value: Double, val scope: Any?)
    private class Pending(val parent: Parent, val up: Boolean, val distance: Double, val depth: Int)

    private val gains = HashMap<VarRef, Gains>()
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
    private var pointScope: Any? = null
    private var reliableStamp = -1L
    private var valueStamp = -1L
    private var collectionStamp = -1L
    private var observed = false

    fun beginNode(level: Int) {
        stamp++
        depth = level
        objective = Double.NaN
        pointScope = null
        if (pending?.depth != level) pending = null
    }

    val retainedEntries: Int get() = gains.size + parentCount

    val hasReliableHistory: Boolean get() = reliableStamp >= 0L && fresh(reliableStamp)

    val hasValueHistory: Boolean get() = valueStamp >= 0L && fresh(valueStamp)

    val hasCollectionHistory: Boolean get() = collectionStamp >= 0L && fresh(collectionStamp)

    val hasObservations: Boolean get() = observed

    fun clear(report: Boolean = true) {
        generation++
        val retainedCandidates = candidateCount
        candidates = null
        candidateCount = 0
        charge(gains.size.toLong() + retainedCandidates)
        gains.clear()
        trimParents(0)
        pending = null
        objective = Double.NaN
        pointScope = null
        reliableStamp = -1L
        valueStamp = -1L
        collectionStamp = -1L
        observed = false
        if (report) observe("RESET")
    }

    fun record(value: Double, scope: Any? = null) {
        objective = value
        pointScope = scope
        val child = pending ?: return
        pending = null
        val gain = value - child.parent.objective
        val normalized = gain / child.distance
        if (!gain.isFinite() || gain < 0.0 || !normalized.isFinite()) {
            observe("UNUSABLE")
            return
        }
        recordGain(child.parent.variable, child.up, normalized, child.parent.scope, probe = false)
    }

    fun needsProbe(variable: VarRef, up: Boolean, scope: Any): Boolean {
        val history = gains[variable] ?: return true
        val direction = if (up) history.up else history.down
        expire(direction)
        return !direction.stable && !direction.saw(scope)
    }

    fun prospectiveScore(variable: VarRef, value: Double): Double {
        val history = gains[variable] ?: return Double.NaN
        expire(history.down)
        expire(history.up)
        if (history.down.count == 0 || history.up.count == 0) return Double.NaN
        // A new sample cannot make the reliable minimum exceed the latest compatible observation.
        return projectedScore(history.down.latest, history.up.latest, value)
    }

    fun recordProbe(variable: VarRef, point: Double, up: Boolean, bound: Double, scope: Any) {
        if (pointScope !== scope || !point.isFinite()) return
        val fraction = point - floor(point)
        val distance = if (up) 1.0 - fraction else fraction
        if (distance <= DISTANCE_TOL || distance >= 1.0 - DISTANCE_TOL) return
        val gain = (bound - objective) / distance
        if (!gain.isFinite() || gain < 0.0) return
        recordGain(variable, up, gain, scope, probe = true)
    }

    fun introduceCheckedProbeSeed(
        variable: VarRef, scope: Any, priorScope: Any, observedAt: Long, down: Double, up: Double,
    ) {
        if (pointScope !== scope || priorScope === scope || !fresh(observedAt)) return
        val history = gains[variable]
        if (history != null) {
            expire(history.down)
            expire(history.up)
            if (history.down.count > 0 || history.up.count > 0) return
        }
        recordGain(variable, false, down, priorScope, probe = true, observedAt = observedAt)
        recordGain(variable, true, up, priorScope, probe = true, observedAt = observedAt)
    }

    fun describeReference(variable: VarRef, scope: Any): String {
        val entry = gains[variable] ?: return "downCount=0 upCount=0"
        fun describe(side: String, direction: Direction): String {
            val current = direction.count > 0 && fresh(direction.stamp)
            val prior = direction.count > 1 && current && fresh(direction.previousStamp)
            return "${side}Count=${if (prior) 2 else if (current) 1 else 0}" +
                " ${side}Same=${direction.saw(scope)} ${side}Latest=${direction.latest}" +
                " ${side}Prior=${direction.previous} ${side}Stamp=${direction.stamp}"
        }
        return describe("down", entry.down) + " " + describe("up", entry.up)
    }

    fun visitDiagnosticScores(values: (VarRef) -> Double, visit: (VarRef, Double) -> Unit) {
        val entries = candidates ?: return
        for (index in 0 until candidateCount) {
            val variable = entries[index] ?: continue
            val entry = gains[variable] ?: continue
            val down = entry.down
            val up = entry.up
            if (!down.stable || !up.stable || !fresh(down.previousStamp) || !fresh(up.previousStamp)) continue
            val value = values(variable)
            if (!value.isFinite() || (variable is VarRef.Bool && value !in 0.0..1.0)) continue
            val fraction = value - floor(value)
            if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) continue
            val score = projectedScore(down.gain, up.gain, value)
            if (score.isFinite() && score > 0.0) visit(variable, score)
        }
    }

    private fun recordGain(
        variable: VarRef, up: Boolean, normalized: Double, scope: Any?, probe: Boolean, observedAt: Long = stamp,
    ) {
        val history = gains.getOrPut(variable) { Gains(variable) }
        expire(history.down)
        expire(history.up)
        val direction = if (up) history.up else history.down
        if (scope != null && direction.saw(scope)) {
            observe("SAME_PARENT")
            return
        }
        direction.previousScope = direction.latestScope
        direction.latestScope = scope
        direction.previous = direction.latest
        direction.previousStamp = direction.stamp
        direction.latest = normalized
        direction.count = minOf(direction.count + 1, RELIABILITY)
        direction.stamp = observedAt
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
                    if (remainsFresh(pairStamp, false)) observe("RESTART_CONFIRMED")
                }
            } else observe("UNSTABLE")
        }
        val side = if (up) "UP" else "DOWN"
        observe(if (probe) "PROBE_" + side else side)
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
        if (depth !in 0 until MAX_DEPTH || !objective.isFinite() || !value.isFinite()) return
        val fraction = value - floor(value)
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) return
        val records = parents ?: run {
            charge(MAX_DEPTH.toLong())
            arrayOfNulls<Parent>(MAX_DEPTH).also { parents = it }
        }
        records[depth] = Parent(objective, variable, value, pointScope)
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
        if (downGain != 0.0 && upGain != 0.0) charge(2L)
        return projectedScore(downGain, upGain, value)
    }

    private fun projectedScore(downGain: Double, upGain: Double, value: Double): Double {
        if (downGain == 0.0 || upGain == 0.0) return 0.0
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
        if (direction.count > 0 && !fresh(direction.stamp)) {
            direction.count = 0
            direction.latestScope = null
            direction.previousScope = null
            direction.latest = 0.0
            direction.previous = 0.0
            observe("EXPIRED")
        } else if (direction.count >= RELIABILITY && !fresh(direction.previousStamp)) {
            direction.count = 1
            direction.previousScope = null
            direction.previous = 0.0
            observe("EXPIRED")
        }
    }

    private fun fresh(stamp: Long): Boolean = remainsFresh(stamp, this.stamp - stamp <= maxAge)

    private companion object {
        const val MAX_DEPTH = 128
        const val MAX_CANDIDATES = 8192
        const val RELIABILITY = 2
        const val DISTANCE_TOL = 1e-6
    }
}
