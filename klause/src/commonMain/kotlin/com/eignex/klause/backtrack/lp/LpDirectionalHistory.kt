package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.sqrt

internal class LpDirectionalHistory(
    private val observe: (String) -> Unit,
    private val maxAge: Long = 256L,
    private val trace: ((String) -> Unit)? = null,
    private val charge: (Long) -> Unit = {},
) {
    private class Direction {
        var count = 0
        var latest = 0.0
        var previous = 0.0
        var stamp = 0L
        var previousStamp = 0L
        var latestScope: Any? = null
        var previousScope: Any? = null
        var parentNode = 0L
        var previousParentNode = 0L

        fun saw(scope: Any): Boolean =
            (count > 0 && latestScope === scope) || (count >= RELIABILITY && previousScope === scope)

        val gain: Double get() = if (count >= RELIABILITY) minOf(latest, previous) else latest

        val stable: Boolean get() = count >= RELIABILITY && maxOf(latest, previous) <= minOf(latest, previous) * 2.0
    }

    private class Gains(val variable: VarRef, val down: Direction = Direction(), val up: Direction = Direction()) {
        var indexed = false
    }
    private class Parent(val objective: Double, val variable: VarRef, val value: Double, val scope: Any?, val node: Long)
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
        if (pending?.depth != level) dropPending("different-depth")
    }

    val retainedEntries: Int get() = gains.size + parentCount

    val hasReliableHistory: Boolean get() = reliableStamp >= 0L && stamp - reliableStamp <= maxAge

    val hasValueHistory: Boolean get() = valueStamp >= 0L && stamp - valueStamp <= maxAge

    val hasCollectionHistory: Boolean get() = collectionStamp >= 0L && stamp - collectionStamp <= maxAge

    val hasObservations: Boolean get() = observed

    fun clear(report: Boolean = true, traceReason: String = "search-reset") {
        traceFlow("reset") { "reason=$traceReason variables=${gains.size} candidates=$candidateCount" }
        tracePending("history-reset")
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
        traceFlow("ordinary-bound") {
            "var=${child.parent.variable} up=${child.up} parent=${child.parent.node} " +
                "parentBound=${child.parent.objective} childBound=$value sameSnapshot=${child.parent.scope === scope}"
        }
        if (!gain.isFinite() || gain < 0.0 || !normalized.isFinite()) {
            traceFlow("rejected") { "source=ordinary reason=gain var=${child.parent.variable} up=${child.up} parent=${child.parent.node}" }
            observe("UNUSABLE")
            return
        }
        recordGain(child.parent.variable, child.up, normalized, child.parent.scope, child.parent.node, probe = false)
    }

    fun needsProbe(variable: VarRef, up: Boolean, scope: Any): Boolean {
        val history = gains[variable] ?: return true
        val direction = if (up) history.up else history.down
        expire(variable, up, direction)
        return !direction.stable && !direction.saw(scope)
    }

    fun prospectiveScore(variable: VarRef, value: Double): Double {
        val history = gains[variable] ?: return Double.NaN
        expire(variable, false, history.down)
        expire(variable, true, history.up)
        if (history.down.count == 0 || history.up.count == 0) return Double.NaN
        // A new sample cannot make the reliable minimum exceed the latest compatible observation.
        return projectedScore(history.down.latest, history.up.latest, value)
    }

    fun recordProbe(variable: VarRef, point: Double, up: Boolean, bound: Double, scope: Any) {
        if (pointScope !== scope || !point.isFinite()) {
            traceFlow("rejected") { "source=paid reason=point-scope var=$variable up=$up bound=$bound" }
            return
        }
        val fraction = point - floor(point)
        val distance = if (up) 1.0 - fraction else fraction
        if (distance <= DISTANCE_TOL || distance >= 1.0 - DISTANCE_TOL) return
        val gain = (bound - objective) / distance
        if (!gain.isFinite() || gain < 0.0) {
            traceFlow("rejected") { "source=paid reason=gain var=$variable up=$up bound=$bound parentBound=$objective" }
            return
        }
        recordGain(variable, up, gain, scope, stamp, probe = true)
    }

    private fun recordGain(
        variable: VarRef, up: Boolean, normalized: Double, scope: Any?, parentNode: Long, probe: Boolean,
    ) {
        val history = gains.getOrPut(variable) { Gains(variable) }
        expire(variable, false, history.down)
        expire(variable, true, history.up)
        val direction = if (up) history.up else history.down
        if (scope != null && direction.saw(scope)) {
            traceFlow("duplicate") {
                "source=${if (probe) "paid" else "ordinary"} var=$variable up=$up parent=$parentNode " +
                    "latestParent=${direction.parentNode} previousParent=${direction.previousParentNode}"
            }
            observe("SAME_PARENT")
            return
        }
        direction.previousScope = direction.latestScope
        direction.latestScope = scope
        direction.previousParentNode = direction.parentNode
        direction.parentNode = parentNode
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
        val side = if (up) "UP" else "DOWN"
        traceFlow("stored") {
            "source=${if (probe) "paid" else "ordinary"} var=$variable up=$up parent=$parentNode gain=$normalized " +
                "down=${history.down.count}/${history.down.stable}/${history.down.parentNode}/${history.down.previousParentNode} " +
                "upHistory=${history.up.count}/${history.up.stable}/${history.up.parentNode}/${history.up.previousParentNode}"
        }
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
        records[depth] = Parent(objective, variable, value, pointScope, stamp)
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
        dropPending("next-decision")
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
        traceFlow("entered") { "var=${parent.variable} up=$up parent=${parent.node} childDepth=$level parentBound=${parent.objective}" }
    }

    fun infeasible() {
        if (pending != null) observe("INFEASIBLE")
        dropPending("infeasible")
    }

    fun finishNode() {
        if (pending != null) observe("MISSING")
        dropPending("no-checked-child-bound")
    }

    private fun tracePending(reason: String) {
        val child = pending ?: return
        traceFlow("dropped") { "reason=$reason var=${child.parent.variable} up=${child.up} parent=${child.parent.node}" }
    }

    private fun dropPending(reason: String) {
        tracePending(reason)
        pending = null
    }

    fun traceBoundIgnored(reason: String) = traceFlow("bound-ignored") {
        val child = pending
        "reason=$reason parent=${child?.parent?.node} var=${child?.parent?.variable} up=${child?.up}"
    }

    fun traceProbe(variable: VarRef, directions: String, allowance: Long, work: Long, down: Double?, up: Double?) =
        traceFlow("probe-return") { "var=$variable directions=$directions allowance=$allowance work=$work down=$down up=$up" }

    fun traceRank(variable: VarRef, value: Double, score: Double) = traceFlow("rank") {
        val record = gains[variable]
        "var=$variable value=$value score=$score down=${record?.down?.count} up=${record?.up?.count}"
    }

    fun traceSideOrder(variable: VarRef, value: Double, ordinaryUp: Boolean, preferredUp: Boolean) =
        traceFlow("side-order") {
            val record = checkNotNull(gains[variable])
            "var=$variable value=$value ordinaryUp=$ordinaryUp preferredUp=$preferredUp " +
                "down=${record.down.gain} up=${record.up.gain} downParents=${record.down.parentNode}/${record.down.previousParentNode} " +
                "upParents=${record.up.parentNode}/${record.up.previousParentNode}"
        }

    fun traceCorroboration(
        baseline: VarRef, anchor: Any, allowance: Long, value: (VarRef) -> Double,
        cancellation: ExecutionControl, open: (VarRef) -> Boolean,
    ): Long {
        if (trace == null || gains.isEmpty() || cancellation()) return 0L
        val work = 12L * gains.size
        if (work > allowance) {
            traceFlow("corroboration-unfunded") { "baseline=$baseline allowance=$allowance work=$work" }
            return 0L
        }
        val version = generation
        charge(work)
        if (version != generation) return work
        for ((variable, record) in gains) {
            if (cancellation()) break
            if (variable == baseline) continue
            val downAge = stamp - record.down.stamp
            val upAge = stamp - record.up.stamp
            if (record.down.count == 0 || record.up.count == 0 || downAge > maxAge || upAge > maxAge ||
                record.down.latest <= 0.0 || record.up.latest <= 0.0 ||
                record.down.saw(anchor) || record.up.saw(anchor)
            ) continue
            val point = value(variable)
            val fraction = point - floor(point)
            val undecided = open(variable)
            val eligible = undecided && fraction > DISTANCE_TOL && fraction < 1.0 - DISTANCE_TOL &&
                (variable !is VarRef.Bool || point in 0.0..1.0)
            traceFlow("corroboration") {
                "baseline=$baseline var=$variable eligible=$eligible open=$undecided point=$point " +
                    "allowance=$allowance work=$work downAge=$downAge upAge=$upAge " +
                    "downParent=${record.down.parentNode} upParent=${record.up.parentNode} " +
                    "downGain=${record.down.latest} upGain=${record.up.latest}"
            }
        }
        return work
    }

    private inline fun traceFlow(event: String, fields: () -> String) {
        if (trace != null) trace.invoke("owner=${hashCode()} epoch=$generation node=$stamp event=$event ${fields()}")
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
        expire(variable, false, history.down)
        expire(variable, true, history.up)
        if (!history.down.stable || !history.up.stable) return null
        val fraction = value - floor(value)
        if (fraction <= DISTANCE_TOL || fraction >= 1.0 - DISTANCE_TOL) return null
        return history
    }

    fun preferUnderObservedDirection(variable: VarRef, value: Double): Boolean? {
        if (!value.isFinite() || (variable is VarRef.Bool && value !in 0.0..1.0)) return null
        val history = gains[variable] ?: return null
        expire(variable, false, history.down)
        expire(variable, true, history.up)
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

    private fun expire(variable: VarRef, up: Boolean, direction: Direction) {
        if (direction.count > 0 && stamp - direction.stamp > maxAge) {
            traceFlow("expired") {
                "var=$variable up=$up reason=latest parent=${direction.parentNode} age=${stamp - direction.stamp}"
            }
            direction.count = 0
            direction.latestScope = null
            direction.previousScope = null
            direction.latest = 0.0
            direction.previous = 0.0
            observe("EXPIRED")
        } else if (direction.count >= RELIABILITY && stamp - direction.previousStamp > maxAge) {
            traceFlow("expired") {
                "var=$variable up=$up reason=previous parent=${direction.previousParentNode} age=${stamp - direction.previousStamp}"
            }
            direction.count = 1
            direction.previousScope = null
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
