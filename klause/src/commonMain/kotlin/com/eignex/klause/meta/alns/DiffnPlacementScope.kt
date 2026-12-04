package com.eignex.klause.meta.alns

import com.eignex.klause.arithmetic.difference.DifferenceEdge
import com.eignex.klause.arithmetic.difference.DifferenceFragment
import com.eignex.klause.arithmetic.difference.appendDifferenceEdges
import com.eignex.klause.arithmetic.difference.appendNegatedDifferenceEdges
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.DiffnEndIndex
import com.eignex.klause.solver.Sample

internal object DiffnPlacementScope {
    private data class Side(val origin: Int, val size: Int)
    private data class Box(val x: Side, val y: Side) {
        fun side(axis: Int): Side = if (axis == 0) x else y
    }

    private data class Border(val first: Int, val second: Int) {
        companion object {
            fun ordered(a: Int, b: Int): Border = Border(minOf(a, b), maxOf(a, b))
        }
    }

    private data class Direction(val from: Int, val to: Int, val bound: Long) {
        fun touches(columns: Set<Int>): Boolean = from in columns || to in columns
    }

    fun proposal(problem: BakedProblem, center: Sample): Sequence<Assumptions?> = sequence {
        val boxes = LinkedHashSet<Box>()
        val origins = HashSet<Int>()
        val ends = DiffnEndIndex()
        val equations = ArrayList<IndexedValue<Linear>>()
        val folded = DiffnSpanEqualities()
        val clauses = ArrayList<Clause>()
        val directions = HashMap<Int, Direction>()
        val ambiguous = HashSet<Int>()
        val edges = ArrayList<DifferenceEdge>(2)
        var largest: Box? = null
        var length = 0L
        var axis = 0
        for ((factorId, factor) in problem.factors.withIndex()) {
            yield(null)
            when (factor) {
                is Diffn -> if (factor.varSize) {
                    for (i in 0 until factor.n) {
                        yield(null)
                        val x = Side(factor.xs[i], factor.widthVars?.get(i) ?: -1)
                        val y = Side(factor.ys[i], factor.heightVars?.get(i) ?: -1)
                        val box = Box(x, y)
                        if (!boxes.add(box)) continue
                        origins.add(x.origin)
                        origins.add(y.origin)
                        ends.addRectangle(x.origin, y.origin, x.size, y.size)
                        for (candidateAxis in 0..1) {
                            val side = box.side(candidateAxis)
                            if (side.size < 0) continue
                            val span = center.intValue(side.size)
                            if (span > length && span > problem.rootIntDomain(side.size).min) {
                                length = span
                                largest = box
                                axis = candidateAxis
                            }
                        }
                    }
                }

                is Linear -> if (factor.op == LinearOp.EQ && factor.boolVars.isEmpty()) {
                    if (factor.vars.size in 2..3) equations.add(IndexedValue(factorId, factor))
                    if (factor.vars.size >= 3) folded.add(factor)
                }

                is ReifiedLinear -> {
                    if (factor.vars.size != 2 || (factor.op != LinearOp.LE && factor.op != LinearOp.GE)) continue
                    val constants = factor.integerConstants ?: continue
                    val positive = Lit.make(factor.auxBoolVar, true)
                    edges.clear()
                    appendDifferenceEdges(
                        factor.vars, constants.coefficients::at, factor.op, constants.bound,
                        DifferenceFragment.ZERO, positive, edges,
                    )
                    appendNegatedDifferenceEdges(
                        factor.vars, constants.coefficients::at, factor.op, constants.bound,
                        DifferenceFragment.ZERO, Lit.negate(positive), edges,
                    )
                    for (edge in edges) {
                        if (edge.bound >= 0) continue
                        val direction = Direction(edge.source, edge.target, edge.bound)
                        val previous = directions.put(edge.guard, direction)
                        if (previous != null && previous != direction) ambiguous.add(edge.guard)
                    }
                }

                is Clause -> if (!factor.tautological && factor.literals.size > 1) clauses.add(factor)
            }
        }
        val focus = largest ?: return@sequence
        if (directions.isEmpty() || clauses.isEmpty()) return@sequence
        for ((factorId, row) in equations) {
            yield(null)
            ends.addRow(factorId, row)
        }
        val placement = origins.toMutableSet()
        val released = hashSetOf(focus.x.origin, focus.y.origin)
        val boundaryByOrigin = HashMap<Int, Int>()
        val sharedBoundaryOrigins = HashSet<Int>()
        var nextSize = -1
        var nextSpan = Long.MIN_VALUE
        for (box in boxes) {
            for (boxAxis in 0..1) {
                yield(null)
                val side = box.side(boxAxis)
                if (side.size < 0) continue
                if (boxAxis == axis && side.size != focus.side(axis).size) {
                    val span = center.intValue(side.size)
                    if (span > nextSpan && span <= length && problem.rootIntDomain(side.size).max > length) {
                        nextSize = side.size
                        nextSpan = span
                    }
                }
                var end = ends.directLink(side.origin, side.size)
                if (end == null) {
                    for (alias in ends.offsetLinks(side.origin, side.size)) {
                        yield(null)
                        if (alias == null) continue
                        end = alias
                        break
                    }
                }
                val column = end?.variable ?: if (box == focus) {
                    with(folded) { this@sequence.findEnd(side.origin, side.size, origins) }
                } else null
                if (column != null) {
                    placement.add(column)
                    if (box == focus) released.add(column)
                    if (boxAxis == axis) {
                        val existing = boundaryByOrigin.put(side.origin, column)
                        if (existing != null && existing != column) sharedBoundaryOrigins.add(side.origin)
                    }
                }
            }
        }
        if (released.size <= 2) return@sequence

        val held = HashSet<Int>()
        val free = HashSet<Int>()
        val borderOrders = LinkedHashMap<Border, MutableSet<Int>>()
        for (clause in clauses) {
            var active = Lit.NONE
            var isPlacement = false
            for (literal in clause.literals) {
                yield(null)
                val edge = directions[literal]
                if (edge == null || literal in ambiguous) {
                    active = Lit.NONE
                    break
                }
                isPlacement = isPlacement || edge.touches(placement)
                if (Lit.evaluate(literal, center.boolValue(Lit.variable(literal)))) {
                    if (active != Lit.NONE) {
                        active = Lit.NONE
                        break
                    }
                    active = literal
                }
            }
            if (active == Lit.NONE || !isPlacement) continue
            val variable = Lit.variable(active)
            val chosen = directions.getValue(active)
            if (chosen.touches(released)) {
                free.add(variable)
            } else {
                held.add(variable)
                if (clause.literals.size != 2) continue
                val other = directions.getValue(clause.literals.first { it != active })
                if (chosen.from == other.to && chosen.to == other.from) {
                    borderOrders.getOrPut(Border.ordered(chosen.from, chosen.to)) { HashSet() }.add(variable)
                }
            }
        }
        if (held.isEmpty() || free.isEmpty()) return@sequence
        for (origin in sharedBoundaryOrigins) {
            yield(null)
            boundaryByOrigin.remove(origin)
        }
        val reopenedBoundary = reopenClosestNested(center, boundaryByOrigin, borderOrders, free)
        repeat(held.size) { yield(null) }
        val keys = (held - free).toIntArray().sortedArray()
        if (keys.isNotEmpty()) {
            val assumptions = Assumptions(keys, BooleanArray(keys.size) { center.boolValue(keys[it]) },
                intArrayOf(), longArrayOf())
            // A close boundary exchange can grow a different span past the span the repair is compacting.
            yield(if (reopenedBoundary && nextSize >= 0) assumptions.withTightenedMax(nextSize, length) else assumptions)
        }
    }

    private suspend fun SequenceScope<Assumptions?>.reopenClosestNested(
        center: Sample,
        endByOrigin: Map<Int, Int>,
        orders: Map<Border, Set<Int>>,
        free: MutableSet<Int>,
    ): Boolean {
        var bestStarts: Set<Int> = emptySet()
        var bestEnds: Set<Int> = emptySet()
        var closest = Double.POSITIVE_INFINITY
        for ((origins, starts) in orders) {
            yield(null)
            val firstEnd = endByOrigin[origins.first] ?: continue
            val secondEnd = endByOrigin[origins.second] ?: continue
            val ends = orders[Border.ordered(firstEnd, secondEnd)] ?: continue
            val startA = center.intValue(origins.first)
            val startB = center.intValue(origins.second)
            val endA = center.intValue(firstEnd)
            val endB = center.intValue(secondEnd)
            if (startA.compareTo(startB) != -endA.compareTo(endB) || startA == startB) continue
            val distance = kotlin.math.abs(startA.toDouble() - startB.toDouble()) +
                kotlin.math.abs(endA.toDouble() - endB.toDouble())
            if (distance < closest) {
                closest = distance
                bestStarts = starts
                bestEnds = ends
            }
        }
        // Near nested sides can compact by exchanging either border without requiring a joint flip.
        for (guard in bestStarts.asSequence() + bestEnds.asSequence()) {
            yield(null)
            free.add(guard)
        }
        return bestStarts.isNotEmpty()
    }
}
