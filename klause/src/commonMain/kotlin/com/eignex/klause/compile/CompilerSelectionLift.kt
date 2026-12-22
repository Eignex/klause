package com.eignex.klause.compile

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lowering.extremeBounds
import com.eignex.klause.lowering.newBooleanInt
import com.eignex.klause.lowering.newIntExtreme
import com.eignex.klause.lowering.newIntSelection
import com.eignex.klause.lowering.selectionBounds
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntExpr

internal fun Lowering.liftElement(index: IntExpr, items: List<IntExpr>): IntExpr {
    val idx = materializeIntVar(lift(index))
    val entries = items.map { materializeIntVar(lift(it)) }.toIntArray()
    val result = problemBuilder.newIntSelection(idx, LongArray(entries.size) { entries[it].toLong() },
        selectionBounds(entries, intDomains), freshInt = { newIntVar(it) })
    return IntColumn(result)
}

internal fun Lowering.liftIfThenElse(cond: BoolExpr, thenE: IntExpr, elseE: IntExpr): IntExpr {
    val thenId = materializeIntVar(lift(thenE))
    val elseId = materializeIntVar(lift(elseE))
    val literal = lowerToLit(cond)
    val index = problemBuilder.newBooleanInt(literal) { newIntVar(it) }
    val domain = IntDomain(minOf(intDomains[thenId].min, intDomains[elseId].min),
        maxOf(intDomains[thenId].max, intDomains[elseId].max))
    val result = problemBuilder.newIntSelection(index, longArrayOf(elseId.toLong(), thenId.toLong()),
        domain, freshInt = { newIntVar(it) })
    return IntColumn(result)
}

internal fun Lowering.liftMinMax(children: List<IntExpr>, isMin: Boolean): IntExpr {
    val entries = children.map { materializeIntVar(lift(it)) }.toIntArray()
    val result = problemBuilder.newIntExtreme(entries, max = !isMin,
        domain = extremeBounds(entries, intDomains, max = !isMin), freshInt = { newIntVar(it) })
    return IntColumn(result)
}
