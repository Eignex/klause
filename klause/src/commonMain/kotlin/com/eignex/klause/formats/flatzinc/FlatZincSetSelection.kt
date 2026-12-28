package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.table.Element
import com.eignex.klause.lowering.SetLayout
import com.eignex.klause.lowering.literal
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.toSortedIntArray

internal fun FlatZincCompiler.emitSetSelection(constraint: FznConstraint, variableArray: Boolean) {
    expectArity(constraint, 3)
    val index = resolveIntVar(constraint.args[0])
    val result = resolveSetVar(constraint.args[2])
    val variableRows = if (variableArray) resolveSetVarArray(constraint.args[1]) else null
    val constantRows = if (variableArray) null else {
        when (val argument = constraint.args[1]) {
            is FznExpr.ArrayLit -> argument.elements.map { resolveSetLiteral(it) }
            is FznExpr.Ident -> (arrays[argument.name] as? FlatZincArray.IntSetParam)?.values
                ?.map { materializeSetElements(it, argument.name) }
                ?: failHere("array_set_element: expected array of set-of-int parameters")
            else -> failHere("array_set_element: expected a constant set array")
        }
    }
    val count = variableRows?.size ?: checkNotNull(constantRows).size
    if (count == 0) {
        postFalseFactor()
        return
    }
    val universe = collectSelectionUniverse(result, variableRows, constantRows)
    if (universe.isEmpty()) {
        val zero = constInt(0)
        factors.add(Element(index, zero, LongArray(count), arrIsVars = false))
        return
    }
    val absentColumn = constInt(0)
    for (value in universe) {
        val resultColumn = result.literal(value)?.let(::booleanElementView) ?: absentColumn
        val entries = if (variableRows != null) {
            LongArray(count) { row ->
                (variableRows[row].literal(value)?.let(::booleanElementView) ?: absentColumn).toLong()
            }
        } else {
            LongArray(count) { row -> if (checkNotNull(constantRows)[row].binarySearchInt(value) >= 0) 1L else 0L }
        }
        factors.add(Element(index, resultColumn, entries, arrIsVars = variableArray))
    }
}

private fun collectSelectionUniverse(
    result: SetLayout,
    variableRows: List<SetLayout>?,
    constantRows: List<IntArray>?,
): IntArray {
    val universe = IntHashSet()
    for (element in result.universe) universe.add(element)
    if (variableRows != null) {
        for (row in variableRows) for (element in row.universe) universe.add(element)
    } else {
        for (row in checkNotNull(constantRows)) for (element in row) universe.add(element)
    }
    return universe.toSortedIntArray()
}
