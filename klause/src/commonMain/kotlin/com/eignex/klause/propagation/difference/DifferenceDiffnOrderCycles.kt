package com.eignex.klause.propagation.difference

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.subExactOrNull

internal class DifferenceDiffnOrderCycles(private val nodeOf: (Int) -> Int) {
    private enum class Support { Order, Minimum, Maximum }

    private class Arc(val from: Int, val to: Int, val weight: Long, val support: Support)

    class Snapshot {
        var orders: List<DifferenceDiffnOrders.ForcedOrder>? = null
        var version = -1
        var bounds = longArrayOf()
        var usable = false
    }

    class Audit(val usable: Boolean, val conflict: IntArray? = null)

    suspend fun SequenceScope<Unit>.audit(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        orders: List<DifferenceDiffnOrders.ForcedOrder>,
        version: Int,
        snapshot: Snapshot,
    ): Audit {
        if (orders.isEmpty()) return Audit(usable = true)
        val bounds = LongArray(orders.size * 2)
        var same = orders === snapshot.orders && version == snapshot.version && bounds.size == snapshot.bounds.size
        for (index in orders.indices) {
            yield(Unit)
            val range = state.intDomains[orders[index].dimension]
            bounds[2 * index] = range.min
            bounds[2 * index + 1] = range.max
            if (same && (range.min != snapshot.bounds[2 * index] || range.max != snapshot.bounds[2 * index + 1])) same = false
        }
        if (same) return Audit(snapshot.usable)
        val checked = checkCycle(state, graph, guards, orders, bounds)
        if (checked.conflict == null) {
            snapshot.orders = orders
            snapshot.version = version
            snapshot.bounds = bounds
            snapshot.usable = checked.usable
        }
        return checked
    }

    private suspend fun SequenceScope<Unit>.checkCycle(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        orders: List<DifferenceDiffnOrders.ForcedOrder>,
        bounds: LongArray,
    ): Audit {
        val extraNodes = MutableIntIntMap()
        fun vertex(column: Int): Int {
            val native = nodeOf(column)
            if (native >= 0) return native
            val saved = extraNodes.getOrDefault(column, -1)
            if (saved >= 0) return saved
            val added = graph.numNodes + extraNodes.size
            extraNodes.put(column, added)
            return added
        }

        val arcs = ArrayList<Arc>(orders.size * 3)
        for ((index, order) in orders.withIndex()) {
            yield(Unit)
            val before = vertex(order.before)
            val end = vertex(order.end)
            val after = vertex(order.after)
            val lower = subExactOrNull(order.offset, bounds[2 * index]) ?: return Audit(usable = false)
            val upper = subExactOrNull(bounds[2 * index + 1], order.offset) ?: return Audit(usable = false)
            val separation = subExactOrNull(0L, order.offset) ?: return Audit(usable = false)
            // After >= end + offset, and the source equality is before + size = end + offset.
            arcs.add(Arc(after, end, separation, Support.Order))
            arcs.add(Arc(end, before, lower, Support.Minimum))
            arcs.add(Arc(before, end, upper, Support.Maximum))
        }

        val count = graph.numNodes + extraNodes.size
        repeat(graph.numEdges) { yield(Unit) }
        repeat(count) { yield(Unit) }
        val extraFrom = IntArray(arcs.size) { arcs[it].from }
        val extraTo = IntArray(arcs.size) { arcs[it].to }
        val extraWeights = LongArray(arcs.size) { arcs[it].weight }
        val augmented = graph.copyWithExtraEdges(count, extraFrom, extraTo, extraWeights)
        if (!augmented.usable) return Audit(usable = false)
        for (index in arcs.indices) {
            yield(Unit)
            val cycle = augmented.assertEdge(graph.numEdges + index)
            var repairWork = augmented.assertionWork
            while (repairWork-- > 0) yield(Unit)
            if (cycle == null) continue
            val reason = explainCycle(state, guards, orders, bounds, arcs, cycle)
            return Audit(usable = true, conflict = reason)
        }
        return Audit(usable = true)
    }

    private suspend fun SequenceScope<Unit>.explainCycle(
        state: PropagationState,
        guards: IntArray,
        orders: List<DifferenceDiffnOrders.ForcedOrder>,
        bounds: LongArray,
        arcs: List<Arc>,
        cycle: IntArray,
    ): IntArray {
        val premises = IntHashSet()
        for (edge in cycle) {
            yield(Unit)
            if (edge < guards.size) {
                val guard = guards[edge]
                if (guard != DifferenceEdge.ALWAYS) premises.add(Lit.negate(guard))
                continue
            }
            val arc = edge - guards.size
            val ordinal = arc / 3
            val order = orders[ordinal]
            when (arcs[arc].support) {
                Support.Order -> for (literal in order.premises) {
                    yield(Unit)
                    premises.add(literal)
                }
                Support.Minimum -> premises.add(Lit.make(state.atomVarGe(order.dimension, bounds[2 * ordinal]), false))
                Support.Maximum -> premises.add(Lit.make(state.atomVarLe(order.dimension, bounds[2 * ordinal + 1]), false))
            }
        }
        return premises.toIntArray()
    }
}
