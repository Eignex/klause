package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.solution.Assignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray

@InternalKlauseApi
class ElementResultDefinition(val factor: Element) : SweepNode {
    override val out: Int get() = factor.result
    override val outIsBool: Boolean get() = false
    override val boolInputs: IntArray get() = emptyIntArray()
    override val intInputs: IntArray = if (factor.arrIsVars) {
        intArrayOf(factor.idx) + IntArray(factor.arr.size) { factor.arr[it].toInt() }
    } else {
        intArrayOf(factor.idx)
    }

    fun reads(variable: Int, assignment: Assignment): Boolean {
        // Index writes can select a cell that was unselected before the move.
        if (variable == factor.idx) return true
        val position = factor.positionOrNone(assignment.intValue(factor.idx))
        return position >= 0 && factor.arrIsVars && factor.arr[position].toInt() == variable
    }

    fun compute(intOf: (Int) -> Long): Long {
        val position = factor.positionOrNone(intOf(factor.idx))
        return if (position < 0) SweepNode.NO_WRITE else factor.entry(position, intOf)
    }

    override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
        val position = factor.positionOrNone(assignment.intValue(factor.idx))
        if (position < 0) return SweepNode.NO_WRITE
        return domains[out].clamp(factor.entry(position) { assignment.intValue(it) })
    }
}

internal fun elementResultDefinitions(
    problem: Problem,
    hints: IntArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<SweepNode> {
    if (cancellation()) return emptyList()
    val hinted = hintedColumns(hints, problem.numIntVars, cancellation) ?: return emptyList()
    val definitions = ArrayList<SweepNode>()
    for (factor in problem.factors) {
        if (cancellation.definitionStopped()) return emptyList()
        val element = (factor as? Element)?.takeIf { !it.isReal } ?: continue
        val output = element.result
        val bounds = problem.intBounds
        // NO_WRITE reserves Long.MIN_VALUE, so that output remains searched.
        if (!hinted[output] || !bounds.hasLower(output) || bounds.lower(output) == Long.MIN_VALUE) continue
        if (element.arrIsVars) {
            for (i in element.arr.indices) if (cancellation.definitionStopped()) return emptyList()
        }
        definitions += ElementResultDefinition(element)
    }
    return if (cancellation()) emptyList() else definitions
}
