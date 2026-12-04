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
    private data class Box(val x: Side, val y: Side)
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
                        for (side in listOf(x, y)) {
                            if (side.size < 0) continue
                            val span = center.intValue(side.size)
                            if (span > length && span > problem.rootIntDomain(side.size).min) {
                                length = span
                                largest = box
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
        for (box in boxes) {
            for (side in listOf(box.x, box.y)) {
                yield(null)
                if (side.size < 0) continue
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
                }
            }
        }
        if (released.size <= 2) return@sequence

        val held = HashSet<Int>()
        val free = HashSet<Int>()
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
            if (directions.getValue(active).touches(released)) free.add(variable) else held.add(variable)
        }
        if (held.isEmpty() || free.isEmpty()) return@sequence
        repeat(held.size) { yield(null) }
        val keys = (held - free).toIntArray().sortedArray()
        if (keys.isNotEmpty()) {
            yield(Assumptions(keys, BooleanArray(keys.size) { center.boolValue(keys[it]) }, intArrayOf(), longArrayOf()))
        }
    }
}
