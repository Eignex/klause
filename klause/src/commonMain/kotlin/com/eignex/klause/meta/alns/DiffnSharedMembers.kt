package com.eignex.klause.meta.alns

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.DiffnEndBounds
import com.eignex.klause.propagation.DiffnEndIndex
import com.eignex.util.collections.IntHashSet

internal class DiffnSharedMembers(private val problem: BakedProblem) {
    private val byOrigin = Array(2) { HashMap<Int, IntHashSet>() }
    val preparation: Iterator<Unit> = sequence {
        val rectangles = ArrayList<Diffn>()
        val ends = DiffnEndIndex()
        for (factor in problem.factors) {
            yield(Unit)
            if (factor !is Diffn || !factor.varSize) continue
            rectangles.add(factor)
            ends.addRectangles(factor)
        }
        val successors = HashMap<Int, IntHashSet>()
        for ((id, factor) in problem.factors.withIndex()) {
            yield(Unit)
            if (factor !is Linear) continue
            ends.addRow(id, factor)
            addSuccessor(factor, successors)
        }
        for (factor in rectangles) {
            yield(Unit)
            val bounds = ends.links(factor) ?: continue
            yieldAll(readMembers(factor.xs, bounds.x, byOrigin[0], successors))
            yieldAll(readMembers(factor.ys, bounds.y, byOrigin[1], successors))
        }
    }.iterator()

    fun members(axis: Int, origin: Int): IntHashSet? = byOrigin[axis][origin]

    // Both sides of the interval must be present in unconditional unit difference rows.
    private fun addSuccessor(row: Linear, successors: MutableMap<Int, IntHashSet>) {
        if (row.op != LinearOp.LE || row.vars.size != 2 || row.boolVars.isNotEmpty()) return
        val constants = row.integerConstants ?: return
        if (constants.bound > 0) return
        val first = constants.coefficients.at(0)
        val second = constants.coefficients.at(1)
        if (first == 1L && second == -1L) {
            successors.getOrPut(row.vars[0]) { IntHashSet() }.add(row.vars[1])
        } else if (first == -1L && second == 1L) {
            successors.getOrPut(row.vars[1]) { IntHashSet() }.add(row.vars[0])
        }
    }

    private fun readMembers(
        origins: IntArray,
        bounds: Array<DiffnEndBounds?>,
        out: MutableMap<Int, IntHashSet>,
        successors: Map<Int, IntHashSet>,
    ): Sequence<Unit> = sequence {
        for ((slot, origin) in origins.withIndex()) {
            yield(Unit)
            val finish = bounds[slot]?.linked?.variable?.takeIf { it >= 0 } ?: continue
            val near = successors[origin] ?: continue
            for (member in near.toIntArray()) {
                yield(Unit)
                if (successors[member]?.contains(finish) == true) {
                    out.getOrPut(origin) { IntHashSet() }.add(member)
                }
            }
        }
    }
}
