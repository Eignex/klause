package com.eignex.klause.meta.alns

import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.addExactOrNull
import kotlin.math.abs

internal class DiffnOrderScope(private val problem: BakedProblem) {
    private val sharedMembers = DiffnSharedMembers(problem)
    var lastProposalUsedMembers = false
        private set
    private data class Side(val origin: Int, val dimension: Int, val fixedSize: Long) {
        fun length(center: Sample): Long = if (dimension < 0) fixedSize else center.intValue(dimension)
        fun before(other: Side, center: Sample): Boolean =
            addExactOrNull(center.intValue(origin), length(center))?.let { it <= center.intValue(other.origin) } == true
    }

    private data class Box(val x: Side, val y: Side) {
        fun side(axis: Int) = if (axis == 0) x else y
        fun mark(columns: MutableSet<Int>) {
            columns.add(x.origin)
            columns.add(y.origin)
            if (x.dimension >= 0) columns.add(x.dimension)
            if (y.dimension >= 0) columns.add(y.dimension)
        }
    }

    private class Orders {
        val next = LinkedHashMap<Int, MutableSet<Int>>()
        val previous = LinkedHashMap<Int, MutableSet<Int>>()

        fun add(before: Int, after: Int) {
            if (before == after) return
            next.getOrPut(before) { LinkedHashSet() }.add(after)
            previous.getOrPut(after) { LinkedHashSet() }.add(before)
        }
    }

    private data class Anchor(val axis: Int, val origin: Int, val incoming: Boolean, val pressure: Double)

    // Null steps let the caller meter the source scan, graph traversal and pin construction separately
    // from the retained search. All original disjunctions and their booleans remain available to repair.
    fun proposals(objective: LinearObjective, center: Sample): Iterator<Assumptions?> =
        sequence {
            val rectangles = LinkedHashSet<Box>()
            val graph = Array(2) { Orders() }
            for (factor in problem.factors) {
                yield(null)
                if (factor !is Diffn || !factor.varSize) continue
                val boxes = ArrayList<Box>(factor.n)
                for (i in 0 until factor.n) {
                    yield(null)
                    val box = Box(
                        side(factor.xs[i], factor.widthVars, factor.widths, i),
                        side(factor.ys[i], factor.heightVars, factor.heights, i),
                    )
                    boxes.add(box)
                    rectangles.add(box)
                }
                for ((i, a) in boxes.withIndex()) {
                    for (j in i + 1 until boxes.size) {
                        yield(null)
                        val b = boxes[j]
                        if (factor.nonStrict && (zeroArea(a, center) || zeroArea(b, center))) continue
                        val orders = booleanArrayOf(a.x.before(b.x, center), b.x.before(a.x, center),
                            a.y.before(b.y, center), b.y.before(a.y, center))
                        if (orders.count { it } != 1) continue
                        val order = orders.indexOf(true)
                        val axis = order / 2
                        val first = a.side(axis).origin
                        val second = b.side(axis).origin
                        if (order % 2 == 0) graph[axis].add(first, second) else graph[axis].add(second, first)
                    }
                }
            }

            val anchors = ArrayList<Anchor>()
            val widest = arrayOfNulls<Box>(graph.size)
            for ((axis, orders) in graph.withIndex()) {
                val sizeCost = HashMap<Int, Double>()
                for (box in rectangles) {
                    yield(null)
                    val edge = box.side(axis)
                    val width = edge.length(center)
                    if (edge.dimension >= 0 && width > problem.rootIntDomain(edge.dimension).min &&
                        width > (widest[axis]?.side(axis)?.length(center) ?: Long.MIN_VALUE)
                    ) widest[axis] = box
                    val weight = if (edge.dimension < 0) 0.0
                    else abs(objective.intCoefficientValues.getOrElse(edge.dimension) { 0L }.toDouble())
                    val cost = width.toDouble() * (1.0 + weight)
                    sizeCost[edge.origin] = maxOf(sizeCost[edge.origin] ?: 0.0, cost)
                }
                for ((incoming, arcs) in listOf(true to orders.previous, false to orders.next)) {
                    for ((origin, neighbors) in arcs) {
                        var pressure = sizeCost[origin] ?: 0.0
                        for (neighbor in neighbors) {
                            yield(null)
                            pressure += sizeCost[neighbor] ?: 0.0
                        }
                        anchors.add(Anchor(axis, origin, incoming, pressure))
                    }
                }
            }
            val proposed = Array(2) { HashSet<Set<Int>>() }
            while (anchors.isNotEmpty()) {
                var best = 0
                for (i in 1 until anchors.size) {
                    yield(null)
                    if (anchors[i].pressure > anchors[best].pressure) best = i
                }
                val anchor = anchors.removeAt(best)
                val orders = graph[anchor.axis]
                val arcs = if (anchor.incoming) orders.previous else orders.next
                val block = linkedSetOf(anchor.origin)
                val pending = ArrayDeque<Int>().apply { add(anchor.origin) }
                while (pending.isNotEmpty()) {
                    for (neighbor in arcs[pending.removeFirst()].orEmpty()) {
                        yield(null)
                        if (block.add(neighbor)) pending.addLast(neighbor)
                    }
                }
                val usedMembers = releaseSharedMember(block, rectangles, objective, anchor.axis, center)
                if (!usedMembers) {
                    widest[anchor.axis]?.let { largest ->
                        releaseLinkedLargest(block, rectangles, graph[1 - anchor.axis], anchor.axis, largest, center)
                    }
                }
                if (!proposed[anchor.axis].add(block)) continue
                val released = HashSet<Int>()
                val outside = HashSet<Int>()
                val orthogonalOrigins = HashSet<Int>()
                val axisColumns = HashSet<Int>()
                for (box in rectangles) {
                    yield(null)
                    if (box.side(anchor.axis).origin !in block) {
                        box.mark(outside)
                        continue
                    }
                    box.mark(released)
                    val along = box.side(anchor.axis)
                    axisColumns.add(along.origin)
                    if (along.dimension >= 0) axisColumns.add(along.dimension)
                    orthogonalOrigins.add(box.side(1 - anchor.axis).origin)
                }
                val fixed = outside.filterNot { it in released }.ifEmpty {
                    // If the block covers the model, keep its orthogonal origins as the scope boundary.
                    orthogonalOrigins.filterNot { it in axisColumns }
                }.sorted()
                if (fixed.isEmpty()) continue
                val keys = fixed.toIntArray()
                val values = LongArray(keys.size)
                for ((i, variable) in keys.withIndex()) {
                    yield(null)
                    values[i] = center.intValue(variable)
                }
                lastProposalUsedMembers = usedMembers
                yield(Assumptions(
                    intArrayOf(), booleanArrayOf(), keys, values,
                ))
            }
        }.iterator()

    private suspend fun SequenceScope<Assumptions?>.releaseSharedMember(
        block: MutableSet<Int>,
        rectangles: Set<Box>,
        objective: LinearObjective,
        axis: Int,
        center: Sample,
    ): Boolean {
        val preparation = sharedMembers.preparation
        while (preparation.hasNext()) {
            preparation.next()
            yield(null)
        }
        val members = IntHashSet()
        for (origin in block) {
            yield(null)
            val enclosed = sharedMembers.members(axis, origin) ?: continue
            for (member in enclosed.toIntArray()) {
                yield(null)
                members.add(member)
            }
        }
        if (members.isEmpty()) return false

        var bestOrigin = -1
        var bestSlack = 0.0
        for (box in rectangles) {
            yield(null)
            val span = box.side(axis)
            if (span.origin in block || span.dimension < 0) continue
            val slack = span.length(center).toDouble() - problem.rootIntDomain(span.dimension).min.toDouble()
            val weight = objective.intCoefficientValues.getOrElse(span.dimension) { 0L }.coerceAtLeast(0)
            val score = slack * (1.0 + weight.toDouble())
            if (score <= bestSlack) continue
            val enclosed = sharedMembers.members(axis, span.origin) ?: continue
            for (member in enclosed.toIntArray()) {
                yield(null)
                if (member in members) {
                    bestSlack = score
                    bestOrigin = span.origin
                    break
                }
            }
        }
        return bestOrigin >= 0 && block.add(bestOrigin)
    }

    // Perpendicular orders locate the outside span. Keeping intermediate rectangles fixed limits the repair.
    private suspend fun SequenceScope<Assumptions?>.releaseLinkedLargest(
        block: MutableSet<Int>,
        rectangles: Set<Box>,
        orders: Orders,
        axis: Int,
        largest: Box,
        center: Sample,
    ) {
        val span = largest.side(axis)
        if (span.origin in block) return
        val length = span.length(center)
        val otherAxis = 1 - axis
        val targets = HashSet<Int>()
        for (box in rectangles) {
            yield(null)
            val along = box.side(axis)
            if (along.origin !in block) continue
            if (along.length(center) >= length) return
            targets.add(box.side(otherAxis).origin)
        }

        val first = largest.side(otherAxis).origin
        val pending = ArrayDeque<Int>().apply { add(first) }
        val seen = hashSetOf(first)
        val neighbors = listOf(orders.previous, orders.next)
        while (pending.isNotEmpty()) {
            val node = pending.removeFirst()
            yield(null)
            if (node in targets) {
                block.add(span.origin)
                return
            }
            for (direction in neighbors) {
                for (other in direction[node].orEmpty()) {
                    yield(null)
                    if (seen.add(other)) pending.addLast(other)
                }
            }
        }
    }

    private fun side(origin: Int, variables: IntArray?, sizes: LongArray, index: Int): Side =
        if (variables == null) Side(origin, -1, sizes[index]) else Side(origin, variables[index], 0L)

    private fun zeroArea(box: Box, center: Sample): Boolean =
        box.x.length(center) == 0L || box.y.length(center) == 0L
}
