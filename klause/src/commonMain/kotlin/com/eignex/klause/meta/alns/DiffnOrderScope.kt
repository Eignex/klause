package com.eignex.klause.meta.alns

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
    private data class LinkedComponent(val origins: Set<Int>, val primarySpan: Long)
    private data class Expansion(val block: Set<Int>, val span: Side, val target: SpanTarget, val nextOrigin: Int?)
    private data class NarrowOffer(val axis: Int, val origins: Set<Int>)

    data class SpanTarget(val axis: Int, val dimension: Int, val maximum: Long) {
        fun reachedBy(sample: Sample): Boolean = sample.intValue(dimension) <= maximum
    }

    // Null steps let the caller meter the source scan, graph traversal and pin construction separately
    // from the retained search. All original disjunctions and their booleans remain available to repair.
    fun proposals(
        problem: BakedProblem,
        objective: LinearObjective,
        center: Sample,
        preferredWideningAxis: Int? = null,
        offered: (SpanTarget?) -> Unit = {},
        traceOffer: ((Int, Int, Boolean) -> Unit)? = null,
    ): Iterator<Assumptions?> =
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
            val preferExpanded = preferredWideningAxis != null
            val proposed = Array(2) { HashSet<Set<Int>>() }
            val expandedProposals = HashSet<Assumptions>()
            val deferredNarrow = ArrayList<NarrowOffer>()
            while (anchors.isNotEmpty()) {
                var best = 0
                for (i in 1 until anchors.size) {
                    yield(null)
                    val candidate = anchors[i]
                    val current = anchors[best]
                    val preferred = candidate.axis == preferredWideningAxis
                    val currentPreferred = current.axis == preferredWideningAxis
                    val better = if (preferred != currentPreferred) preferred else candidate.pressure > current.pressure
                    if (better) best = i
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
                val expansion = widest[anchor.axis]?.let { largest ->
                    expand(problem, block, rectangles, graph[1 - anchor.axis], anchor.axis, largest, center)
                }
                if (proposed[anchor.axis].add(block)) {
                    if (preferExpanded) {
                        deferredNarrow.add(NarrowOffer(anchor.axis, block))
                    } else {
                        val narrow = scopePins(rectangles, block, anchor.axis, center, keepOrthogonal = true)
                        if (!narrow.isEmpty) {
                            offered(expansion?.target)
                            traceOffer?.invoke(anchor.axis, block.size, false)
                            yield(narrow)
                        }
                    }
                }
                if (expansion != null) {
                    if (preferExpanded && expansion.nextOrigin != null && expansion.block.size > block.size + 1) {
                        val extended = scopePins(
                            rectangles, block + expansion.nextOrigin, anchor.axis, center, keepOrthogonal = false,
                        )
                        if (!extended.isEmpty && expandedProposals.add(extended)) {
                            offered(null)
                            traceOffer?.invoke(anchor.axis, block.size + 1, true)
                            yield(extended)
                        }
                    }
                    val fixed = scopePins(rectangles, expansion.block, anchor.axis, center, keepOrthogonal = false)
                    val scope = if (fixed.isEmpty) {
                        val span = expansion.span
                        framePins(problem, rectangles, block, anchor.axis, span, center)
                            .withTightenedMax(span.dimension, expansion.target.maximum)
                    } else fixed
                    if (expandedProposals.add(scope)) {
                        offered(null)
                        traceOffer?.invoke(anchor.axis, expansion.block.size, true)
                        yield(scope)
                    }
                }
            }
            for ((axis, origins) in deferredNarrow) {
                val narrow = scopePins(rectangles, origins, axis, center, keepOrthogonal = true)
                if (!narrow.isEmpty) {
                    offered(null)
                    traceOffer?.invoke(axis, origins.size, false)
                    yield(narrow)
                }
            }
        }.iterator()

    private suspend fun SequenceScope<Assumptions?>.expand(
        problem: BakedProblem,
        block: MutableSet<Int>,
        rectangles: Set<Box>,
        orders: Orders,
        axis: Int,
        largest: Box,
        center: Sample,
    ): Expansion? {
        val perpendicular = linkedComponent(block, rectangles, orders, axis, largest, center) ?: return null
        val span = largest.side(axis)
        block.add(span.origin)
        val expanded = LinkedHashSet(block)
        var nextOrigin: Int? = null
        var mostShrinkage = 0uL
        for (box in rectangles) {
            yield(null)
            if (box.side(1 - axis).origin !in perpendicular.origins) continue
            val side = box.side(axis)
            expanded.add(side.origin)
            if (side.origin in block || side.dimension < 0) continue
            val length = side.length(center)
            val minimum = problem.rootIntDomain(side.dimension).min
            if (length <= minimum) continue
            val shrinkage = length.toULong() - minimum.toULong()
            if (shrinkage > mostShrinkage) {
                mostShrinkage = shrinkage
                nextOrigin = side.origin
            }
        }
        if (expanded.size == block.size) return null
        val minimum = problem.rootIntDomain(span.dimension).min
        val target = SpanTarget(axis, span.dimension, maxOf(perpendicular.primarySpan, minimum))
        return Expansion(expanded, span, target, nextOrigin)
    }

    private suspend fun SequenceScope<Assumptions?>.framePins(
        problem: BakedProblem,
        rectangles: Set<Box>,
        block: Set<Int>,
        axis: Int,
        outside: Side,
        center: Sample,
    ): Assumptions {
        for (box in rectangles) {
            yield(null)
            val along = box.side(axis).origin
            if (along !in block || along == outside.origin) continue
            val x = problem.rootIntDomain(box.x.origin)
            val y = problem.rootIntDomain(box.y.origin)
            if (center.intValue(box.x.origin) != x.min || center.intValue(box.y.origin) != y.min) continue
            // A corner gives the full component a position without fixing either span.
            var pins = Assumptions.None
            if (x.min < x.max) pins = pins.withInt(box.x.origin, x.min)
            if (y.min < y.max) pins = pins.withInt(box.y.origin, y.min)
            if (!pins.isEmpty) return pins
        }
        return Assumptions.None
    }

    private suspend fun SequenceScope<Assumptions?>.scopePins(
        rectangles: Set<Box>,
        block: Set<Int>,
        axis: Int,
        center: Sample,
        keepOrthogonal: Boolean,
    ): Assumptions {
        val released = HashSet<Int>()
        val outside = HashSet<Int>()
        val orthogonalOrigins = HashSet<Int>()
        val axisColumns = HashSet<Int>()
        for (box in rectangles) {
            yield(null)
            if (box.side(axis).origin !in block) {
                box.mark(outside)
                continue
            }
            box.mark(released)
            if (keepOrthogonal) {
                val along = box.side(axis)
                axisColumns.add(along.origin)
                if (along.dimension >= 0) axisColumns.add(along.dimension)
                orthogonalOrigins.add(box.side(1 - axis).origin)
            }
        }
        val fixed = outside.filterNot { it in released }.ifEmpty {
            orthogonalOrigins.filterNot { it in axisColumns }
        }.sorted()
        val keys = fixed.toIntArray()
        val values = LongArray(keys.size)
        for ((i, variable) in keys.withIndex()) {
            yield(null)
            values[i] = center.intValue(variable)
        }
        return Assumptions(intArrayOf(), booleanArrayOf(), keys, values)
    }

    private suspend fun SequenceScope<Assumptions?>.linkedComponent(
        block: Set<Int>,
        rectangles: Set<Box>,
        orders: Orders,
        axis: Int,
        largest: Box,
        center: Sample,
    ): LinkedComponent? {
        val span = largest.side(axis)
        if (span.origin in block) return null
        val length = span.length(center)
        val otherAxis = 1 - axis
        val targets = HashSet<Int>()
        var primarySpan = Long.MIN_VALUE
        for (box in rectangles) {
            yield(null)
            val along = box.side(axis)
            if (along.origin !in block) continue
            val size = along.length(center)
            if (size >= length) return null
            primarySpan = maxOf(primarySpan, size)
            targets.add(box.side(otherAxis).origin)
        }

        val first = largest.side(otherAxis).origin
        val pending = ArrayDeque<Int>().apply { add(first) }
        val seen = hashSetOf(first)
        val neighbors = listOf(orders.previous, orders.next)
        var linked = false
        while (pending.isNotEmpty()) {
            val node = pending.removeFirst()
            yield(null)
            if (node in targets) linked = true
            for (direction in neighbors) {
                for (other in direction[node].orEmpty()) {
                    yield(null)
                    if (seen.add(other)) pending.addLast(other)
                }
            }
        }
        return if (linked) LinkedComponent(seen, primarySpan) else null
    }

    private fun side(origin: Int, variables: IntArray?, sizes: LongArray, index: Int): Side =
        if (variables == null) Side(origin, -1, sizes[index]) else Side(origin, variables[index], 0L)

    private fun zeroArea(box: Box, center: Sample): Boolean =
        box.x.length(center) == 0L || box.y.length(center) == 0L
}
