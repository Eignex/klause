package com.eignex.klause.lp

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.values
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal inline fun RelaxationBuilder.emitOneHotValues(
    variable: Int,
    crossinline definition: (Long) -> LpAuxiliaryColumn,
    crossinline selector: (value: Long, column: Int) -> Unit,
): Boolean {
    val box = rootDomain(variable)
    val live = liveDomain(variable)
    val columns = IntArrayList()
    val values = LongArrayList()
    box.values.forEach { value ->
        val column = auxColumn(
            0L,
            if (live.contains(value)) 1L else 0L,
            presence = longArrayOf(variable.toLong(), value),
            definition = definition(value),
        )
        columns.add(column)
        values.add(value)
        selector(value, column)
    }
    if (columns.isEmpty()) return false
    row(columns.toIntArray(), LongArray(columns.size) { 1L }, LinearOp.EQ, 1L, Contribution.HULL)
    emitValueChannel(variable, columns, values)
    return true
}

internal fun RelaxationBuilder.emitValueChannel(variable: Int, columns: IntArrayList, values: LongArrayList) =
    hullSumRow(columns.size, variable, -1L, LinearOp.EQ, { columns[it] }, { values[it] })
