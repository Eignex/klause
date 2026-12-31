package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

@InternalKlauseApi
class LpWordRows(val index: LpRowIndex, val values: LongArray) {
    fun columns(columnCount: Int): Csc {
        val valuesByColumn = LongArray(values.size)
        val columns = index.transpose(columnCount) { from, to -> valuesByColumn[to] = values[from] }
        return Csc(columns.offsets, columns.rows, valuesByColumn, this)
    }
}

@InternalKlauseApi
class LpDoubleRows(val index: LpRowIndex, val values: DoubleArray) {
    internal fun columns(columnCount: Int): LpDoubleColumns {
        val valuesByColumn = DoubleArray(values.size)
        val columns = index.transpose(columnCount) { from, to -> valuesByColumn[to] = values[from] }
        return LpDoubleColumns(columns.offsets, columns.rows, valuesByColumn)
    }
}

internal class LpDoubleColumns(val offsets: IntArray, val rows: IntArray, val values: DoubleArray)

private class ColumnLayout(val offsets: IntArray, val rows: IntArray)

// Rows arrive in index order, which also establishes the order within each destination column.
private inline fun LpRowIndex.transpose(columnCount: Int, copy: (Int, Int) -> Unit): ColumnLayout {
    val offsets = IntArray(columnCount + 1)
    for (column in colIdx) offsets[column + 1]++
    for (column in 0 until columnCount) offsets[column + 1] += offsets[column]

    val rows = IntArray(colIdx.size)
    val next = offsets.copyOf()
    for (row in 0 until rowPtr.lastIndex) {
        for (index in rowPtr[row] until rowPtr[row + 1]) {
            val position = next[colIdx[index]]++
            rows[position] = row
            copy(index, position)
        }
    }
    return ColumnLayout(offsets, rows)
}

internal class LpRowBuffer(rowCount: Int) {
    private val rowPtr = IntArray(rowCount + 1)
    private val cols = IntArrayList()
    private val words = LongArrayList()

    fun add(row: Int, column: Int, value: Long) {
        rowPtr[row + 1]++
        cols.add(column)
        words.add(value)
    }

    private fun finishIndex(): LpRowIndex {
        for (row in 0 until rowPtr.lastIndex) rowPtr[row + 1] += rowPtr[row]
        return LpRowIndex(rowPtr, cols.toIntArray())
    }

    fun finishWords(): LpWordRows = LpWordRows(finishIndex(), words.toLongArray())

    fun finishDoubles(): LpDoubleRows =
        LpDoubleRows(finishIndex(), DoubleArray(words.size) { Double.fromBits(words[it]) })
}
