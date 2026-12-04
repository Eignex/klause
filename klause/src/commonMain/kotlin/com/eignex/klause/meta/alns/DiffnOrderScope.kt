package com.eignex.klause.meta.alns

import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Factor
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.addExactOrNull
import kotlin.math.abs

internal object DiffnOrderScope {
    fun hasMultipleVariableFactors(factors: Array<out Factor>): Boolean {
        var found = false
        for (factor in factors) {
            if (factor !is Diffn || !factor.varSize) continue
            if (found) return true
            found = true
        }
        return false
    }

    fun sharedRectangleAdmission(factors: Array<out Factor>): Iterator<Boolean?> = sequence {
        val owners = MutableLongIntMap()
        for ((factorId, factor) in factors.withIndex()) {
            yield(null)
            if (factor !is Diffn || !factor.varSize) continue
            for (box in 0 until factor.n) {
                yield(null)
                val origin = (factor.xs[box].toLong() shl 32) or factor.ys[box].toLong()
                val owner = owners.getOrDefault(origin, factorId)
                if (owner != factorId) {
                    yield(true)
                    return@sequence
                }
                owners.put(origin, factorId)
            }
        }
        yield(false)
    }.iterator()

    private data class Side(val origin: Int, val dimension: Int, val fixedSize: Long) {
        fun length(center: Sample): Long = if (dimension < 0) fixedSize else center.intValue(dimension)
        fun before(other: Side, center: Sample): Boolean =
            addExactOrNull(center.intValue(origin), length(center))?.let { it <= center.intValue(other.origin) } == true
    }

    private data class Box(val x: Side, val y: Side) {
        fun side(axis: Int) = if (axis == 0) x else y
        inline fun forEachColumn(add: (Int) -> Unit) {
            add(x.origin)
            add(y.origin)
            if (x.dimension >= 0) add(x.dimension)
            if (y.dimension >= 0) add(y.dimension)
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
    fun proposals(
        problem: BakedProblem,
        objective: LinearObjective,
        center: Sample,
        preparePlacement: () -> Unit = {},
        pathTrace: ((String) -> Unit)? = null,
        offered: (axis: Int, origins: Int, spanColumn: Int) -> Unit = { _, _, _ -> },
    ): Iterator<Assumptions?> =
        sequence {
            val rectangles = LinkedHashSet<Box>()
            val graph = Array(2) { Orders() }
            var hasPlacementClauses = false
            var hasReifiedPositions = false
            for (factor in problem.factors) {
                yield(null)
                if (factor is Clause && factor.literals.size > 1) hasPlacementClauses = true
                if (factor is ReifiedLinear && factor.vars.size == 2) hasReifiedPositions = true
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
            if (hasPlacementClauses && hasReifiedPositions) preparePlacement()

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
                widest[anchor.axis]?.let { largest ->
                    releaseLinkedLargest(block, rectangles, graph[1 - anchor.axis], anchor.axis, largest, center)
                }
                if (!proposed[anchor.axis].add(block)) continue
                val released = HashSet<Int>()
                val outside = HashSet<Int>()
                val sharedOutside = HashSet<Int>()
                val boundary = ArrayList<Side>()
                val exteriorOrigins = HashSet<Int>()
                val orthogonalOrigins = HashSet<Int>()
                val axisColumns = HashSet<Int>()
                for (box in rectangles) {
                    yield(null)
                    if (box.side(anchor.axis).origin !in block) {
                        box.forEachColumn { if (!outside.add(it)) sharedOutside.add(it) }
                        val side = box.side(1 - anchor.axis)
                        boundary.add(side)
                        exteriorOrigins.add(side.origin)
                        continue
                    }
                    box.forEachColumn { released.add(it) }
                    val along = box.side(anchor.axis)
                    axisColumns.add(along.origin)
                    if (along.dimension >= 0) axisColumns.add(along.dimension)
                    orthogonalOrigins.add(box.side(1 - anchor.axis).origin)
                }
                val perpendicular = releasePerpendicularBoundary(
                    problem, center, graph[1 - anchor.axis], orthogonalOrigins, exteriorOrigins,
                    boundary, sharedOutside, released,
                )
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
                pathTrace?.invoke(
                    "connected Diffn boundary axis=${anchor.axis} block=${block.joinToString(",")} " +
                        "outside=${boundary.joinToString(",") { it.origin.toString() }} " +
                        "perpendicular=${perpendicular?.origin}:${perpendicular?.dimension} " +
                        "released=${outside.filter { it in released }.sorted().joinToString(",")}",
                )
                offered(anchor.axis, block.size, widest[anchor.axis]?.side(anchor.axis)?.dimension ?: -1)
                yield(Assumptions(
                    intArrayOf(), booleanArrayOf(), keys, values,
                ))
            }
        }.iterator()

    private suspend fun SequenceScope<Assumptions?>.releasePerpendicularBoundary(
        problem: BakedProblem,
        center: Sample,
        orders: Orders,
        inside: Set<Int>,
        exteriorOrigins: Set<Int>,
        boundary: List<Side>,
        sharedOutside: Set<Int>,
        released: MutableSet<Int>,
    ): Side? {
        var strongest: Side? = null
        var slack = 0.0
        val directions = listOf(orders.previous, orders.next)
        for (side in boundary) {
            yield(null)
            if (side.dimension < 0 || side.origin in released || side.dimension in released) continue
            if (side.origin in sharedOutside || side.dimension in sharedOutside) continue
            val shrink = side.length(center).toDouble() - problem.rootIntDomain(side.dimension).min.toDouble()
            if (shrink <= slack) continue
            for (direction in directions) {
                for (neighbor in direction[side.origin].orEmpty()) {
                    yield(null)
                    if (neighbor !in inside || neighbor in exteriorOrigins) continue
                    strongest = side
                    slack = shrink
                    break
                }
            }
        }
        if (strongest != null) {
            released.add(strongest.origin)
            released.add(strongest.dimension)
        }
        return strongest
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
