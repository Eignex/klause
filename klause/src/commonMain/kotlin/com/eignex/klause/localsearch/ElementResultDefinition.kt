package com.eignex.klause.localsearch

import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.solver.Assignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray

internal class ElementResultDefinition private constructor(
    val factor: Element?,
    private val elementDef: SweepNode.ElementDef?,
) : SweepNode {
    constructor(factor: Element) : this(factor, null)

    constructor(def: SweepNode.ElementDef) : this(null, def)

    override val out: Int get() = factor?.result ?: checkNotNull(elementDef).out
    override val outIsBool: Boolean get() = false
    override val boolInputs: IntArray get() = emptyIntArray()
    val idx: Int get() = factor?.idx ?: checkNotNull(elementDef).indexVar
    val indexOffset: Int get() = factor?.indexOffset ?: checkNotNull(elementDef).indexOffset
    val arrIsVars: Boolean get() = factor?.arrIsVars ?: checkNotNull(elementDef).isVariableArray
    val arrSize: Int get() = factor?.arr?.size ?: checkNotNull(elementDef).arraySize

    fun entryAt(position: Int): Long =
        factor?.arr?.get(position) ?: checkNotNull(elementDef).entryAt(position)

    fun matches(element: Element): Boolean = factor === element || (
        out == element.result && idx == element.idx && indexOffset == element.indexOffset &&
            arrIsVars == element.arrIsVars && arrSize == element.arr.size &&
            (0 until arrSize).all { entryAt(it) == element.arr[it] }
        )

    override val intInputs: IntArray = when {
        factor != null -> if (factor.arrIsVars) {
            intArrayOf(factor.idx) + IntArray(factor.arr.size) { factor.arr[it].toInt() }
        } else {
            intArrayOf(factor.idx)
        }
        else -> checkNotNull(elementDef).intInputs
    }

    fun reads(variable: Int, assignment: Assignment): Boolean {
        // Index writes can select a cell that was unselected before the move.
        if (variable == idx) return true
        val index = assignment.intValue(idx)
        return arrIsVars && index >= indexOffset && index < indexOffset.toLong() + arrSize &&
            entryAt((index - indexOffset).toInt()).toInt() == variable
    }

    fun compute(intOf: (Int) -> Long): Long {
        val index = intOf(idx)
        if (index < indexOffset || index >= indexOffset.toLong() + arrSize) {
            return SweepNode.NO_WRITE
        }
        val entry = entryAt((index - indexOffset).toInt())
        return if (arrIsVars) intOf(entry.toInt()) else entry
    }

    override fun eval(assignment: Assignment, domains: Array<IntDomain>): Long {
        val index = assignment.intValue(idx)
        if (index < indexOffset || index >= indexOffset.toLong() + arrSize) {
            return SweepNode.NO_WRITE
        }
        val entry = entryAt((index - indexOffset).toInt())
        val value = if (arrIsVars) assignment.intValue(entry.toInt()) else entry
        return domains[out].clamp(value)
    }
}

internal fun elementResultDefinitions(
    problem: Problem,
    hints: IntArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<SweepNode> {
    if (cancellation()) return emptyList()
    val hinted = BooleanArray(problem.numIntVars)
    for (v in hints) {
        if (cancellation.definitionStopped()) return emptyList()
        if (v in hinted.indices) hinted[v] = true
    }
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
