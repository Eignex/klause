package com.eignex.klause.propagation.difference

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.DiffnEnds
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class DifferenceDiffnSource(val factorId: Int, val factor: Diffn, val ends: DiffnEnds)

internal class DifferenceDiffnOrders(sources: List<DifferenceDiffnSource>, nodeOf: (Int) -> Int) {
    private class Axis(val origin: Int, val end: Int, val originVertex: Int, val endVertex: Int, val offset: Long)
    private class Box(val x: Axis, val y: Axis, val dimensions: IntArray)
    private class Group(val boxes: List<Box>)
    private class Order(val before: Axis, val after: Axis)
    private class DomainRefutation(val before: Int, val minimum: Long, val after: Int, val maximum: Long)
    class ForcedOrder(val after: Int, val end: Int, val offset: Long, val premises: IntArray)

    private val groups: List<Group>
    val premises: IntArray
    val variables: IntArray
    private val positiveDimensions: IntArray
    val enabled: Boolean get() = groups.isNotEmpty()

    init {
        val definitions = IntHashSet()
        groups = buildList {
            for (source in sources) {
                val factor = source.factor
                val ends = source.ends
                val boxes = ArrayList<Box>()
                for (slot in 0 until factor.n) {
                    val xEnd = ends.x[slot]?.linked ?: continue
                    val yEnd = ends.y[slot]?.linked ?: continue
                    val x = axis(factor.xs[slot], xEnd, nodeOf) ?: continue
                    val y = axis(factor.ys[slot], yEnd, nodeOf) ?: continue
                    val positive = IntArrayList(2)
                    if (factor.nonStrict) {
                        val w = factor.widthVars
                        if (w == null && factor.widths[slot] <= 0) continue
                        if (w != null) positive.add(w[slot])
                        val h = factor.heightVars
                        if (h == null && factor.heights[slot] <= 0) continue
                        if (h != null) positive.add(h[slot])
                    }
                    definitions.add(xEnd.sumFactor)
                    definitions.add(yEnd.sumFactor)
                    if (xEnd.offsetFactor >= 0) definitions.add(xEnd.offsetFactor)
                    if (yEnd.offsetFactor >= 0) definitions.add(yEnd.offsetFactor)
                    boxes.add(Box(x, y, positive.toIntArray()))
                }
                if (boxes.size < 2) continue
                definitions.add(source.factorId)
                add(Group(boxes))
            }
        }
        premises = definitions.toIntArray()
        positiveDimensions = groups.flatMap { group -> group.boxes.flatMap { it.dimensions.toList() } }.distinct().toIntArray()
        variables = groups.flatMap { group ->
            group.boxes.flatMap { box -> listOf(box.x.origin, box.x.end, box.y.origin, box.y.end) + box.dimensions.toList() }
        }.distinct().toIntArray()
    }

    private fun axis(origin: Int, end: DiffnEnd, nodeOf: (Int) -> Int): Axis? {
        if (end.variable < 0 || end.cellOffset == Long.MAX_VALUE) return null
        val originVertex = nodeOf(origin)
        val endVertex = nodeOf(end.variable)
        return Axis(origin, end.variable, originVertex, endVertex, end.cellOffset + 1)
    }

    fun positiveCount(state: PropagationState): Int = positiveDimensions.count { variable ->
        state.checkFiniteWork()
        state.intDomains[variable].min > 0L
    }

    fun discover(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        forced: MutableList<ForcedOrder>,
    ): IntArray? {
        forced.clear()
        if (groups.isEmpty() || state.incremental) return null
        val visits = ExecutionControl {
            state.checkFiniteWork()
            false
        }
        for (group in groups) {
            for ((i, first) in group.boxes.withIndex()) {
                for (j in i + 1 until group.boxes.size) {
                    state.checkFiniteWork()
                    val second = group.boxes[j]
                    if (first.dimensions.any { state.intDomains[it].min <= 0L } ||
                        second.dimensions.any { state.intDomains[it].min <= 0L }
                    ) continue
                    checkPair(state, graph, guards, first, second, visits, forced)?.let { return it }
                }
            }
        }
        return null
    }

    private fun checkPair(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        first: Box,
        second: Box,
        visits: ExecutionControl,
        forced: MutableList<ForcedOrder>,
    ): IntArray? {
        val domains = ArrayList<DomainRefutation>(3)
        val paths = ArrayList<IntArray>(3)
        var survivor: Order? = null
        for (order in arrayOf(Order(first.x, second.x), Order(second.x, first.x),
            Order(first.y, second.y), Order(second.y, first.y))) {
            val before = order.before
            val after = order.after
            val earliest = state.intDomains[before.end].min
            val latest = state.intDomains[after.origin].max
            val earliestFinish = sum(earliest, before.offset)
            if (earliestFinish != null && earliestFinish > latest) {
                domains.add(DomainRefutation(before.end, earliest, after.origin, latest))
                continue
            }
            if (before.endVertex >= 0 && after.originVertex >= 0) {
                graph.shortestPathsFrom(before.endVertex, intArrayOf(after.originVertex), visits)
                val distance = graph.distanceTo(after.originVertex)
                if (distance < before.offset) {
                    paths.add(graph.pathTo(after.originVertex, visits))
                    continue
                }
            }
            if (survivor != null) return null
            survivor = order
        }
        // A relative path is the new information. The ordinary Diffn already handles local origins and minima.
        if (paths.isEmpty()) return null
        val reasons = IntHashSet()
        for (domain in domains) {
            reasons.add(lower(state, domain.before, domain.minimum))
            reasons.add(upper(state, domain.after, domain.maximum))
        }
        for (path in paths) for (edge in path) {
            visits()
            val guard = guards[edge]
            if (guard != DifferenceEdge.ALWAYS) reasons.add(Lit.negate(guard))
        }
        for (dimension in first.dimensions) reasons.add(lower(state, dimension, 1L))
        for (dimension in second.dimensions) reasons.add(lower(state, dimension, 1L))
        if (survivor == null) return reasons.toIntArray()

        val order = ForcedOrder(survivor.after.origin, survivor.before.end, survivor.before.offset, reasons.toIntArray())
        forced.add(order)
        return enforce(state, order)
    }

    fun replay(state: PropagationState, forced: MutableList<ForcedOrder>): IntArray? {
        val iterator = forced.iterator()
        while (iterator.hasNext()) {
            state.checkFiniteWork()
            val order = iterator.next()
            val stillProven = order.premises.all { premise ->
                state.checkFiniteWork()
                state.litTruth(premise) == false
            }
            if (!stillProven) {
                iterator.remove()
                continue
            }
            enforce(state, order)?.let { return it }
        }
        return null
    }

    private fun enforce(state: PropagationState, order: ForcedOrder): IntArray? {
        val earliest = state.intDomains[order.end].min
        val nextMin = sum(earliest, order.offset)
        if (nextMin != null && nextMin > state.intDomains[order.after].min) {
            val reason = order.premises + lower(state, order.end, earliest)
            if (!state.tightenIntMin(order.after, nextMin, reason)) {
                return reason + upper(state, order.after, state.intDomains[order.after].max)
            }
        }
        val latest = state.intDomains[order.after].max
        val endMax = difference(latest, order.offset)
        if (endMax != null && endMax < state.intDomains[order.end].max) {
            val reason = order.premises + upper(state, order.after, latest)
            if (!state.tightenIntMax(order.end, endMax, reason)) {
                return reason + lower(state, order.end, state.intDomains[order.end].min)
            }
        }
        return null
    }

    private fun lower(state: PropagationState, column: Int, value: Long): Int =
        Lit.make(state.atomVarGe(column, value), false)

    private fun upper(state: PropagationState, column: Int, value: Long): Int =
        Lit.make(state.atomVarLe(column, value), false)

    private fun sum(a: Long, b: Long): Long? {
        val total = a + b
        return if (((a xor total) and (b xor total)) < 0L) null else total
    }

    private fun difference(a: Long, b: Long): Long? {
        val total = a - b
        return if (((a xor b) and (a xor total)) < 0L) null else total
    }
}
