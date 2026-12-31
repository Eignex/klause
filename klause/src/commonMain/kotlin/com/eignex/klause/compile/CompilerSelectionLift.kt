package com.eignex.klause.compile

import com.eignex.klause.factor.table.Element
import com.eignex.klause.lowering.extremeBounds
import com.eignex.klause.lowering.newBooleanInt
import com.eignex.klause.lowering.newIntExtreme
import com.eignex.klause.lowering.newIntSelection
import com.eignex.klause.lowering.selectionBounds
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit

internal fun Lowering.liftElement(index: IntExpr, items: List<IntExpr>): IntExpr {
    val idx = materializeIntVar(lift(index))
    if (items.all { it is IntLit }) {
        val values = LongArray(items.size) { (items[it] as IntLit).value.toLong() }
        val result = newInt(values.min(), values.max())
        factors += Element(idx, result, values, arrIsVars = false, indexOffset = 0)
        return IntColumn(result)
    }
    val entries = items.map { materializeIntVar(lift(it)) }.toIntArray()
    return selectColumn(idx, entries)
}

internal fun Lowering.liftIfThenElse(cond: BoolExpr, thenE: IntExpr, elseE: IntExpr): IntExpr {
    val thenId = materializeIntVar(lift(thenE))
    val elseId = materializeIntVar(lift(elseE))
    val literal = lowerToLit(cond)
    val index = newBooleanInt(literal)
    return selectColumn(index, intArrayOf(elseId, thenId))
}

private fun Lowering.selectColumn(index: Int, entries: IntArray): IntColumn {
    val result = newIntSelection(index, LongArray(entries.size) { entries[it].toLong() },
        selectionBounds(entries, intDomains))
    markOpen(result, entries.any(::isOpenLower), entries.any(::isOpenUpper))
    return IntColumn(result)
}

internal fun Lowering.liftMinMax(children: List<IntExpr>, isMin: Boolean): IntExpr {
    val entries = children.map { materializeIntVar(lift(it)) }.toIntArray()
    val result = newIntExtreme(entries, max = !isMin,
        domain = extremeBounds(entries, intDomains, max = !isMin))
    // A single finite operand bounds a minimum above or a maximum below.
    val lower = if (isMin) entries.any(::isOpenLower) else entries.all(::isOpenLower)
    val upper = if (isMin) entries.all(::isOpenUpper) else entries.any(::isOpenUpper)
    markOpen(result, lower, upper)
    return IntColumn(result)
}
