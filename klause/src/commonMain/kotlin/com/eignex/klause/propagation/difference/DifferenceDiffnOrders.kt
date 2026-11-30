package com.eignex.klause.propagation.difference

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.DiffnEnds
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

internal class DifferenceDiffnSource(val factorId: Int, val factor: Diffn, val ends: DiffnEnds)

internal class DifferenceDiffnOrders(sources: List<DifferenceDiffnSource>, nodeOf: (Int) -> Int) {
    private class Axis(val origin: Int, val end: Int, val dimension: Int, val originVertex: Int, val endVertex: Int, val offset: Long)
    private class Box(val x: Axis, val y: Axis, val dimensions: IntArray)
    private class Group(val boxes: List<Box>)
    private class Order(val before: Axis, val after: Axis)
    private class DomainRefutation(val before: Int, val minimum: Long, val after: Int, val maximum: Long)
    private class OriginVertex(val column: Int) {
        val outgoing = ArrayList<ForcedOrder>()
        val parents = IntArrayList()
        var reached = false
        var nextEdge = 0
        var component = -1
    }
    class ForcedOrder(
        val before: Int,
        val after: Int,
        val end: Int,
        val dimension: Int,
        val offset: Long,
        val premises: IntArray,
    )
    class Sweep {
        lateinit var steps: Iterator<Unit>
        var conflict: IntArray? = null
        var positiveCount = 0
        var discovered = false
        lateinit var forced: MutableList<ForcedOrder>

        fun advance(state: PropagationState) {
            while (steps.hasNext()) {
                state.checkFiniteWork()
                steps.next()
            }
        }
    }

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
                    val xDimension = factor.widthVars?.get(slot) ?: continue
                    val x = axis(factor.xs[slot], xDimension, xEnd, nodeOf) ?: continue
                    val yDimension = factor.heightVars?.get(slot) ?: continue
                    val y = axis(factor.ys[slot], yDimension, yEnd, nodeOf) ?: continue
                    definitions.add(xEnd.sumFactor)
                    definitions.add(yEnd.sumFactor)
                    if (xEnd.offsetFactor >= 0) definitions.add(xEnd.offsetFactor)
                    if (yEnd.offsetFactor >= 0) definitions.add(yEnd.offsetFactor)
                    boxes.add(Box(x, y, if (factor.nonStrict) intArrayOf(xDimension, yDimension) else intArrayOf()))
                }
                if (boxes.size < 2) continue
                definitions.add(source.factorId)
                add(Group(boxes))
            }
        }
        premises = definitions.toIntArray()
        positiveDimensions = groups.flatMap { group -> group.boxes.flatMap { it.dimensions.toList() } }.distinct().toIntArray()
        variables = groups.flatMap { group ->
            group.boxes.flatMap { box -> listOf(box.x.origin, box.x.end, box.x.dimension, box.y.origin, box.y.end, box.y.dimension) }
        }.distinct().toIntArray()
    }

    private fun axis(origin: Int, dimension: Int, end: DiffnEnd, nodeOf: (Int) -> Int): Axis? {
        if (end.variable < 0 || end.cellOffset == Long.MAX_VALUE) return null
        val originVertex = nodeOf(origin)
        val endVertex = nodeOf(end.variable)
        return Axis(origin, end.variable, dimension, originVertex, endVertex, end.cellOffset + 1)
    }

    fun sweep(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        forced: MutableList<ForcedOrder>,
        previousPositive: Int,
        rescan: Boolean,
    ): Sweep = Sweep().also { sweep ->
        sweep.forced = forced
        sweep.steps = sequence {
            for (column in positiveDimensions) {
                yield(Unit)
                if (state.intDomains[column].min > 0L) sweep.positiveCount++
            }
            sweep.discovered = rescan || previousPositive != sweep.positiveCount
            if (sweep.discovered) {
                val discovered = ArrayList<ForcedOrder>()
                sweep.conflict = discover(state, graph, guards, discovered)
                if (sweep.conflict != null) return@sequence
                sweep.forced = discovered
            } else {
                validateOrders(state, forced)
            }
            sweep.conflict = enforceOrders(state, sweep.forced)
        }.iterator()
    }

    private suspend fun SequenceScope<Unit>.discover(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        forced: MutableList<ForcedOrder>,
    ): IntArray? {
        for (group in groups) {
            for ((i, first) in group.boxes.withIndex()) {
                for (j in i + 1 until group.boxes.size) {
                    yield(Unit)
                    val second = group.boxes[j]
                    if (first.dimensions.any { state.intDomains[it].min <= 0L } ||
                        second.dimensions.any { state.intDomains[it].min <= 0L }
                    ) continue
                    checkPair(state, graph, guards, first, second, forced)?.let { return it }
                }
            }
        }
        return null
    }

    private suspend fun SequenceScope<Unit>.checkPair(
        state: PropagationState,
        graph: IncrementalDifferenceGraph,
        guards: IntArray,
        first: Box,
        second: Box,
        forced: MutableList<ForcedOrder>,
    ): IntArray? {
        val domains = ArrayList<DomainRefutation>(3)
        val paths = ArrayList<IntArray>(3)
        var structuralRefutation = false
        var survivor: Order? = null
        for (order in arrayOf(Order(first.x, second.x), Order(second.x, first.x),
            Order(first.y, second.y), Order(second.y, first.y))) {
            val before = order.before
            val after = order.after
            if (before.end == after.origin && before.offset > 0L) {
                structuralRefutation = true
                continue
            }
            val earliest = state.intDomains[before.end].min
            val latest = state.intDomains[after.origin].max
            val earliestFinish = sum(earliest, before.offset)
            if (earliestFinish != null && earliestFinish > latest) {
                domains.add(DomainRefutation(before.end, earliest, after.origin, latest))
                continue
            }
            if (before.endVertex >= 0 && after.originVertex >= 0 &&
                graph.mayRefuteLinkedOrder(before.endVertex, after.originVertex, before.offset)
            ) {
                yieldAll(graph.linkedPathSteps(before.endVertex, after.originVertex))
                val distance = graph.linkedDistanceTo(after.originVertex)
                if (distance < before.offset) {
                    val path = IntArrayList()
                    for (edge in graph.linkedPathTo(after.originVertex)) {
                        yield(Unit)
                        path.add(edge)
                    }
                    paths.add(path.toIntArray())
                    continue
                }
            }
            if (survivor != null) return null
            survivor = order
        }
        // A relative path is the new information. The ordinary Diffn already handles local origins and minima.
        if (paths.isEmpty() && !structuralRefutation) return null
        val reasons = IntHashSet()
        for (domain in domains) {
            reasons.add(lower(state, domain.before, domain.minimum))
            reasons.add(upper(state, domain.after, domain.maximum))
        }
        for (path in paths) for (edge in path) {
            yield(Unit)
            val guard = guards[edge]
            if (guard != DifferenceEdge.ALWAYS) reasons.add(Lit.negate(guard))
        }
        for (dimension in first.dimensions) reasons.add(lower(state, dimension, 1L))
        for (dimension in second.dimensions) reasons.add(lower(state, dimension, 1L))
        if (survivor == null) return reasons.toIntArray()

        val before = survivor.before
        val order = ForcedOrder(before.origin, survivor.after.origin, before.end, before.dimension, before.offset, reasons.toIntArray())
        forced.add(order)
        return null
    }

    private suspend fun SequenceScope<Unit>.validateOrders(state: PropagationState, forced: MutableList<ForcedOrder>) {
        var index = 0
        while (index < forced.size) {
            yield(Unit)
            val stillProven = forced[index].premises.all { premise ->
                yield(Unit)
                state.litFalse(premise)
            }
            if (stillProven) {
                index++
                continue
            }
            // Swap with the final entry so invalidating a shared guard does linear work.
            forced[index] = forced.last()
            forced.removeAt(forced.lastIndex)
        }
    }

    private suspend fun SequenceScope<Unit>.enforceOrders(state: PropagationState, forced: List<ForcedOrder>): IntArray? {
        positiveCycle(state, forced)?.let { return it }
        for (order in forced) {
            yield(Unit)
            enforce(state, order)?.let { return it }
        }
        return null
    }

    // An order contributes its rectangle's live minimum size to the origin-to-origin path.
    private suspend fun SequenceScope<Unit>.positiveCycle(state: PropagationState, forced: List<ForcedOrder>): IntArray? {
        if (forced.isEmpty()) return null
        val byColumn = MutableIntObjectMap<OriginVertex>()
        val vertices = IntArrayList()
        val positiveOrders = ArrayList<ForcedOrder>()
        fun vertex(column: Int) = byColumn.getOrPut(column) {
            vertices.add(column)
            OriginVertex(column)
        }
        for (order in forced) {
            yield(Unit)
            val minimum = state.intDomains[order.dimension].min
            if (minimum >= 0L) {
                vertex(order.before).outgoing.add(order)
                vertex(order.after).parents.add(order.before)
            }
            if (minimum > 0L) positiveOrders.add(order)
        }
        if (positiveOrders.isEmpty()) return null
        labelOriginComponents(byColumn, vertices)
        for (positive in positiveOrders) {
            yield(Unit)
            val before = checkNotNull(byColumn[positive.before])
            val after = checkNotNull(byColumn[positive.after])
            if (before.component != after.component) continue
            val path = checkNotNull(originPath(byColumn, positive.after, positive.before))
            val premises = IntHashSet()
            for (order in path + positive) {
                yield(Unit)
                for (literal in order.premises) {
                    yield(Unit)
                    premises.add(literal)
                }
                val minimum = if (order === positive) 1L else 0L
                premises.add(lower(state, order.dimension, minimum))
            }
            return premises.toIntArray()
        }
        return null
    }

    // Reverse finish order groups exactly the origins that can reach one another on nonnegative arcs.
    private suspend fun SequenceScope<Unit>.labelOriginComponents(
        byColumn: MutableIntObjectMap<OriginVertex>,
        vertices: IntArrayList,
    ) {
        val finish = IntArrayList()
        val stack = ArrayList<OriginVertex>()
        for (i in 0 until vertices.size) {
            yield(Unit)
            val root = checkNotNull(byColumn[vertices[i]])
            if (root.reached) continue
            root.reached = true
            stack.add(root)
            while (stack.isNotEmpty()) {
                yield(Unit)
                val top = stack.last()
                if (top.nextEdge < top.outgoing.size) {
                    val child = checkNotNull(byColumn[top.outgoing[top.nextEdge++].after])
                    if (child.reached) continue
                    child.reached = true
                    stack.add(child)
                } else {
                    stack.removeAt(stack.lastIndex)
                    finish.add(top.column)
                }
            }
        }

        for (i in finish.size - 1 downTo 0) {
            yield(Unit)
            val root = checkNotNull(byColumn[finish[i]])
            if (root.component >= 0) continue
            root.component = i
            stack.add(root)
            while (stack.isNotEmpty()) {
                yield(Unit)
                val top = stack.removeAt(stack.lastIndex)
                for (p in 0 until top.parents.size) {
                    yield(Unit)
                    val parent = checkNotNull(byColumn[top.parents[p]])
                    if (parent.component >= 0) continue
                    parent.component = i
                    stack.add(parent)
                }
            }
        }
    }

    private suspend fun SequenceScope<Unit>.originPath(
        byColumn: MutableIntObjectMap<OriginVertex>,
        start: Int,
        finish: Int,
    ): List<ForcedOrder>? {
        val seen = IntHashSet()
        val via = MutableIntObjectMap<ForcedOrder>()
        val queue = IntArrayDeque()
        seen.add(start)
        queue.addLast(start)
        while (!queue.isEmpty()) {
            yield(Unit)
            val vertex = queue.removeFirst()
            if (vertex == finish) {
                val path = ArrayList<ForcedOrder>()
                var current = finish
                while (current != start) {
                    yield(Unit)
                    val order = checkNotNull(via[current])
                    path.add(order)
                    current = order.before
                }
                return path
            }
            for (next in checkNotNull(byColumn[vertex]).outgoing) {
                yield(Unit)
                if (!seen.add(next.after)) continue
                via.put(next.after, next)
                queue.addLast(next.after)
            }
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
