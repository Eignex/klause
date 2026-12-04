package com.eignex.klause.meta.alns

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Factor
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.DiffnEnd
import com.eignex.klause.propagation.DiffnEndIndex
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.subExactOrNull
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
    private data class Separation(val before: Side, val after: Side)
    private data class PathBoundary(val box: Box, val viaEnd: Boolean)

    // Null steps let the caller meter the source scan, graph traversal and pin construction separately
    // from the retained search. All original disjunctions and their booleans remain available to repair.
    fun proposals(
        problem: BakedProblem,
        objective: LinearObjective,
        center: Sample,
        pathTrace: ((String) -> Unit)? = null,
        offered: (axis: Int, origins: Int, spanColumn: Int) -> Unit = { _, _, _ -> },
    ): Iterator<Assumptions?> =
        sequence {
            val rectangles = LinkedHashSet<Box>()
            val graph = Array(2) { Orders() }
            val differenceSystems = ArrayList<DifferenceSystem>()
            val extentRows = ArrayList<IndexedValue<Linear>>()
            val spanEqualities = DiffnSpanEqualities()
            val origins = HashSet<Int>()
            val linkedEnds = DiffnEndIndex()
            val separations = LinkedHashSet<Separation>()
            for ((factorId, factor) in problem.factors.withIndex()) {
                yield(null)
                when (factor) {
                    is DifferenceSystem -> if (!factor.privateVertices && factor.indexGuards.isEmpty()) {
                        differenceSystems.add(factor)
                    }
                    is Linear -> {
                        if (factor.vars.size in 2..3) extentRows.add(IndexedValue(factorId, factor))
                        if (factor.vars.size >= 3) spanEqualities.add(factor)
                    }
                    else -> Unit
                }
                if (factor !is Diffn || !factor.varSize) continue
                val boxes = ArrayList<Box>(factor.n)
                for (i in 0 until factor.n) {
                    yield(null)
                    val box = Box(
                        side(factor.xs[i], factor.widthVars, factor.widths, i),
                        side(factor.ys[i], factor.heightVars, factor.heights, i),
                    )
                    boxes.add(box)
                    if (rectangles.add(box)) {
                        linkedEnds.addRectangle(box.x.origin, box.y.origin, box.x.dimension, box.y.dimension)
                        origins.add(box.x.origin)
                        origins.add(box.y.origin)
                    }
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
                        val first = a.side(axis)
                        val second = b.side(axis)
                        val separation = if (order % 2 == 0) Separation(first, second) else Separation(second, first)
                        graph[axis].add(separation.before.origin, separation.after.origin)
                        separations.add(separation)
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
            val paths = arrayOfNulls<IntArray>(graph.size)
            val traceEnds = IntArray(graph.size) { -1 }
            val knownEnds = HashMap<Side, DiffnEnd?>()
            var supportGraph: DiffnScopePaths? = null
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
                val boundary = ArrayList<Box>()
                val exteriorOrigins = HashSet<Int>()
                val orthogonalOrigins = HashSet<Int>()
                val axisColumns = HashSet<Int>()
                for (box in rectangles) {
                    yield(null)
                    if (box.side(anchor.axis).origin !in block) {
                        box.forEachColumn { if (!outside.add(it)) sharedOutside.add(it) }
                        boundary.add(box)
                        exteriorOrigins.add(box.side(1 - anchor.axis).origin)
                        continue
                    }
                    box.forEachColumn { released.add(it) }
                    val along = box.side(anchor.axis)
                    axisColumns.add(along.origin)
                    if (along.dimension >= 0) axisColumns.add(along.dimension)
                    orthogonalOrigins.add(box.side(1 - anchor.axis).origin)
                }
                val supportedSpan = widest[anchor.axis]?.side(anchor.axis)?.takeIf {
                    boundary.size > 1 && it.origin in block
                }
                if (supportedSpan != null && differenceSystems.isNotEmpty() && paths[anchor.axis] == null) {
                    if (supportGraph == null) {
                        repeat(problem.numIntVars) { yield(null) }
                        val indexed = DiffnScopePaths(center)
                        for ((id, row) in extentRows) {
                            yield(null)
                            linkedEnds.addRow(id, row)
                        }
                        for (system in differenceSystems) {
                            for (edge in system.edges) {
                                yield(null)
                                indexed.add(edge)
                            }
                        }
                        for ((before, after) in separations) {
                            yield(null)
                            val end = resolveEnd(before, linkedEnds, knownEnds) ?: continue
                            val offset = addExactOrNull(end.cellOffset, 1L) ?: continue
                            val bound = subExactOrNull(0L, offset) ?: continue
                            indexed.add(DifferenceEdge(after.origin, end.variable, bound))
                        }
                        supportGraph = indexed
                    }
                    val end = resolveEnd(supportedSpan, linkedEnds, knownEnds)?.variable
                        ?: with(spanEqualities) {
                            this@sequence.findEnd(supportedSpan.origin, supportedSpan.dimension, origins)
                        }
                    traceEnds[anchor.axis] = end ?: -1
                    paths[anchor.axis] = with(checkNotNull(supportGraph)) {
                        this@sequence.support(supportedSpan.origin, end ?: -1, supportedSpan.length(center))
                    }
                }
                val perpendicular = perpendicularBoundary(
                    problem, center, graph[1 - anchor.axis], orthogonalOrigins, exteriorOrigins,
                    boundary, 1 - anchor.axis, sharedOutside, released,
                )
                val pathBoundary = paths[anchor.axis]?.takeIf { supportedSpan != null }?.let { support ->
                    firstBoundaryOnSupport(support, boundary, sharedOutside, linkedEnds, knownEnds, anchor.axis, perpendicular)
                }
                if (pathBoundary?.viaEnd != true && perpendicular != null) {
                    released.add(perpendicular.origin)
                    released.add(perpendicular.dimension)
                }
                pathBoundary?.box?.forEachColumn { released.add(it) }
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
                        "outside=${boundary.joinToString(",") { it.side(1 - anchor.axis).origin.toString() }} " +
                        "perpendicular=${perpendicular?.origin}:${perpendicular?.dimension} " +
                        "released=${outside.filter { it in released }.sorted().joinToString(",")} " +
                        "spanOrigin=${supportedSpan?.origin} end=${traceEnds[anchor.axis]} " +
                        "vertices=${paths[anchor.axis]?.joinToString(",")} " +
                        "pathPick=${pathBoundary?.box?.side(anchor.axis)?.origin} viaEnd=${pathBoundary?.viaEnd}",
                )
                offered(anchor.axis, block.size, widest[anchor.axis]?.side(anchor.axis)?.dimension ?: -1)
                yield(Assumptions(
                    intArrayOf(), booleanArrayOf(), keys, values,
                ))
            }
        }.iterator()

    private suspend fun SequenceScope<Assumptions?>.resolveEnd(
        side: Side,
        index: DiffnEndIndex,
        known: MutableMap<Side, DiffnEnd?>,
    ): DiffnEnd? {
        if (side.dimension < 0 || side in known) return known[side]
        var link = index.directLink(side.origin, side.dimension)
        if (link == null) {
            val aliases = index.offsetLinks(side.origin, side.dimension).iterator()
            while (aliases.hasNext()) {
                yield(null)
                link = aliases.next()
                if (link != null) break
            }
        }
        known[side] = link
        return link
    }

    private suspend fun SequenceScope<Assumptions?>.firstBoundaryOnSupport(
        support: IntArray,
        boundary: List<Box>,
        sharedOutside: Set<Int>,
        linkedEnds: DiffnEndIndex,
        knownEnds: MutableMap<Side, DiffnEnd?>,
        axis: Int,
        perpendicular: Side?,
    ): PathBoundary? {
        if (support.isEmpty()) return null
        val byEnd = HashMap<Int, Box>()
        val byOrigin = HashMap<Int, Box>()
        val repeated = HashSet<Int>()
        for (box in boundary) {
            yield(null)
            if (box.side(1 - axis) == perpendicular) continue
            if (box.x.dimension < 0 || box.y.dimension < 0) continue
            if (box.x.origin in sharedOutside || box.y.origin in sharedOutside ||
                box.x.dimension in sharedOutside || box.y.dimension in sharedOutside
            ) continue
            val side = box.side(axis)
            byOrigin[side.origin] = box
            val end = resolveEnd(side, linkedEnds, knownEnds)?.variable ?: continue
            if (end < 0) continue
            if (byEnd.put(end, box) != null) repeated.add(end)
        }
        var firstOrigin: Box? = null
        for (vertex in support) {
            yield(null)
            if (vertex !in repeated) byEnd[vertex]?.let { return PathBoundary(it, viaEnd = true) }
            if (firstOrigin == null) firstOrigin = byOrigin[vertex]
        }
        return firstOrigin?.let { PathBoundary(it, viaEnd = false) }
    }

    private suspend fun SequenceScope<Assumptions?>.perpendicularBoundary(
        problem: BakedProblem,
        center: Sample,
        orders: Orders,
        inside: Set<Int>,
        exteriorOrigins: Set<Int>,
        boundary: List<Box>,
        axis: Int,
        sharedOutside: Set<Int>,
        released: Set<Int>,
    ): Side? {
        var strongest: Side? = null
        var slack = 0.0
        val directions = listOf(orders.previous, orders.next)
        for (box in boundary) {
            yield(null)
            val side = box.side(axis)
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
