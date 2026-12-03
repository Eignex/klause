package com.eignex.klause.simplex.basis

// Until a Schur product changes a coefficient, the live basis is a submatrix of the input.
internal class LuSparsePrefix(
    private val source: BasisSource,
    private val basisColumns: IntArray,
    private val unitRows: IntArray,
    private val activeRows: BooleanArray,
) {
    val rowDegree = IntArray(basisColumns.size)
    val columnDegree = IntArray(basisColumns.size)
    private val activeColumns = BooleanArray(basisColumns.size) { true }
    private val rowOffsets = IntArray(basisColumns.size + 1)
    private var rowColumns: IntArray? = null
    val inputEntries: Int
    val finite: Boolean

    init {
        var stored = 0
        var allFinite = true
        for (column in basisColumns.indices) {
            val unit = unitRows[column]
            if (unit >= 0) {
                stored++
                rowDegree[unit]++
                columnDegree[column]++
            } else {
                val input = basisColumns[column]
                val start = source.pointers[input]
                val end = source.pointers[input + 1]
                stored += end - start
                for (entry in start until end) {
                    val value = source.values[entry]
                    if (!value.isFinite()) allFinite = false
                    if (value != 0.0) {
                        rowDegree[source.rows[entry]]++
                        columnDegree[column]++
                    }
                }
            }
        }
        inputEntries = stored
        finite = allFinite
        for (row in rowDegree.indices) rowOffsets[row + 1] = rowOffsets[row] + rowDegree[row]
    }

    private fun rowAdjacency(): IntArray {
        rowColumns?.let { return it }
        val columns = IntArray(rowOffsets.last())
        val next = rowOffsets.copyOf()
        for (column in basisColumns.indices) {
            forEachStoredInColumn(column) { row, _ -> columns[next[row]++] = column }
        }
        rowColumns = columns
        return columns
    }

    fun valueAt(row: Int, column: Int): Double {
        if (unitRows[column] >= 0) return if (unitRows[column] == row) 1.0 else 0.0
        val input = basisColumns[column]
        val entry = source.rows.binarySearch(row, source.pointers[input], source.pointers[input + 1])
        return if (entry >= 0) source.values[entry] else 0.0
    }

    fun forEachLiveInColumn(column: Int, action: (Int, Double) -> Unit) {
        if (activeColumns[column]) {
            forEachStoredInColumn(column) { row, value -> if (activeRows[row]) action(row, value) }
        }
    }

    private inline fun forEachStoredInColumn(column: Int, action: (Int, Double) -> Unit) {
        val unit = unitRows[column]
        if (unit >= 0) {
            action(unit, 1.0)
        } else {
            val input = basisColumns[column]
            for (entry in source.pointers[input] until source.pointers[input + 1]) {
                val value = source.values[entry]
                if (value != 0.0) action(source.rows[entry], value)
            }
        }
    }

    fun collectColumns(row: Int, output: IntArray): Int {
        val columns = rowAdjacency()
        var count = 0
        for (entry in rowOffsets[row] until rowOffsets[row + 1]) {
            val column = columns[entry]
            if (activeColumns[column]) output[count++] = column
        }
        return count
    }

    fun singleColumn(row: Int): Int {
        val columns = rowAdjacency()
        for (entry in rowOffsets[row] until rowOffsets[row + 1]) {
            val column = columns[entry]
            if (activeColumns[column]) return column
        }
        error("Live singleton row has no column")
    }

    fun retireColumn(column: Int) {
        activeColumns[column] = false
    }
}
