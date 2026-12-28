package com.eignex.klause.simplex.basis

// Dynamic packed column/row storage with in-place compaction. Active entries for column j live in
// colRows[colStart[j] until colEnd[j]] (and parallel colVals), and active column indices for row i live
// in rowCols[rowStart[i] until rowEnd[i]]. Every freed or elbow-room slot strictly below the active tail
// is marked with -1 so compaction can sweep linearly in place without auxiliary maps or sorting.
internal class PackedLuIncidence(private val n: Int, private val compactScratch: IntArray) {
    val colStart = IntArray(n)
    val colEnd = IntArray(n)
    var colRows = IntArray(0)
        private set
    var colVals = DoubleArray(0)
        private set
    var colTail = 0
    var colLive = 0

    val rowStart = IntArray(n)
    val rowEnd = IntArray(n)
    var rowCols = IntArray(0)
        private set
    var rowTail = 0
    var rowLive = 0

    fun colLength(column: Int): Int = colEnd[column] - colStart[column]

    fun rowLength(row: Int): Int = rowEnd[row] - rowStart[row]

    fun reset() {
        colStart.fill(0)
        colEnd.fill(0)
        rowStart.fill(0)
        rowEnd.fill(0)
        colTail = 0
        colLive = 0
        rowTail = 0
        rowLive = 0
        val capLimit = maxOf(n * 4, 1024)
        if (colRows.size > capLimit) {
            colRows = IntArray(0)
            colVals = DoubleArray(0)
        }
        if (rowCols.size > capLimit) {
            rowCols = IntArray(0)
        }
    }

    // Expects per-column counts in colEnd and per-row counts in rowEnd; converts them into packed write cursors.
    fun prepareForLoad(totalNnz: Int) {
        val initialCap = initialCapacity(totalNnz)
        if (colRows.size < initialCap) {
            colRows = IntArray(initialCap)
            colVals = DoubleArray(initialCap)
        }
        if (rowCols.size < initialCap) {
            rowCols = IntArray(initialCap)
        }
        var colCursor = 0
        var rowCursor = 0
        for (i in 0 until n) {
            val cCount = colEnd[i]
            if (cCount == 0) {
                colStart[i] = 0
                colEnd[i] = 0
            } else {
                colStart[i] = colCursor
                colEnd[i] = colCursor
                colCursor += cCount
            }
            val rCount = rowEnd[i]
            if (rCount == 0) {
                rowStart[i] = 0
                rowEnd[i] = 0
            } else {
                rowStart[i] = rowCursor
                rowEnd[i] = rowCursor
                rowCursor += rCount
            }
        }
        colTail = totalNnz
        colLive = totalNnz
        rowTail = totalNnz
        rowLive = totalNnz
    }

    fun appendLoaded(row: Int, column: Int, value: Double) {
        val colPos = colEnd[column]++
        colRows[colPos] = row
        colVals[colPos] = value
        val rowPos = rowEnd[row]++
        rowCols[rowPos] = column
    }

    fun columnValue(column: Int, row: Int): Double {
        val rows = colRows
        val end = colEnd[column]
        for (p in colStart[column] until end) {
            if (rows[p] == row) return colVals[p]
        }
        return 0.0
    }

    fun removeRowFromColumn(column: Int, row: Int): Double {
        val rows = colRows
        val start = colStart[column]
        val end = colEnd[column]
        for (p in start until end) {
            if (rows[p] == row) {
                val value = colVals[p]
                val last = end - 1
                if (p != last) {
                    rows[p] = rows[last]
                    colVals[p] = colVals[last]
                }
                rows[last] = -1
                if (last == start) {
                    colStart[column] = 0
                    colEnd[column] = 0
                } else {
                    colEnd[column] = last
                }
                colLive--
                return value
            }
        }
        return 0.0
    }

    // Removes every entry in `column` whose row carries a non-negative pivot index in `removedMark` in one
    // linear pass, invoking `onRemoved(pivot, value)` for each removed entry.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    inline fun removeMarkedRowsFromColumn(
        column: Int,
        removedMark: IntArray,
        onRemoved: (pivot: Int, value: Double) -> Boolean,
    ): Boolean {
        val start = colStart[column]
        val end = colEnd[column]
        val rows = colRows
        val vals = colVals
        var write = start
        for (p in start until end) {
            val r = rows[p]
            val piv = removedMark[r]
            if (piv >= 0) {
                if (!onRemoved(piv, vals[p])) {
                    if (write < p) {
                        rows.copyInto(rows, write, p, end)
                        vals.copyInto(vals, write, p, end)
                        val newEnd = write + (end - p)
                        rows.fill(-1, newEnd, end)
                        colLive -= p - write
                        colEnd[column] = newEnd
                    }
                    return false
                }
            } else {
                if (write != p) {
                    rows[write] = r
                    vals[write] = vals[p]
                }
                write++
            }
        }
        if (write < end) {
            rows.fill(-1, write, end)
            colLive -= end - write
            if (write == start) {
                colStart[column] = 0
                colEnd[column] = 0
            } else {
                colEnd[column] = write
            }
        }
        return true
    }

    fun removeColumnFromRow(row: Int, column: Int) {
        val cols = rowCols
        val start = rowStart[row]
        val end = rowEnd[row]
        for (p in start until end) {
            if (cols[p] == column) {
                val last = end - 1
                if (p != last) cols[p] = cols[last]
                cols[last] = -1
                if (last == start) {
                    rowStart[row] = 0
                    rowEnd[row] = 0
                } else {
                    rowEnd[row] = last
                }
                rowLive--
                return
            }
        }
    }

    fun clearColumn(column: Int) {
        val start = colStart[column]
        val end = colEnd[column]
        if (end > start) {
            colRows.fill(-1, start, end)
            colLive -= end - start
        }
        colStart[column] = 0
        colEnd[column] = 0
    }

    fun clearRow(row: Int) {
        val start = rowStart[row]
        val end = rowEnd[row]
        if (end > start) {
            rowCols.fill(-1, start, end)
            rowLive -= end - start
        }
        rowStart[row] = 0
        rowEnd[row] = 0
    }

    // Ensures `add` contiguous slots immediately follow colEnd[column] so fill-in appends stay linear.
    fun prepareColumnAppend(column: Int, add: Int) {
        val start = colStart[column]
        val end = colEnd[column]
        val len = end - start
        if (len > 0) {
            if (end == colTail && colTail.toLong() + add <= colRows.size) return
            if (end + add <= colTail && hasFreeSlots(colRows, end, add)) return
        }
        val newLen = len + add
        val pad = maxOf(2, newLen shr 1)
        val reserve = newLen + pad
        ensureColSpace(reserve)
        val newStart = colTail
        if (len > 0) {
            val oldStart = colStart[column]
            val oldEnd = colEnd[column]
            colRows.copyInto(colRows, newStart, oldStart, oldEnd)
            colVals.copyInto(colVals, newStart, oldStart, oldEnd)
            colRows.fill(-1, oldStart, oldEnd)
        }
        colRows.fill(-1, newStart + len, newStart + reserve)
        colStart[column] = newStart
        colEnd[column] = newStart + len
        colTail = newStart + reserve
    }

    fun addColumnToRow(row: Int, column: Int) {
        val start = rowStart[row]
        val end = rowEnd[row]
        val len = end - start
        if (len > 0) {
            if (end < rowTail && rowCols[end] == -1) {
                rowCols[end] = column
                rowEnd[row] = end + 1
                rowLive++
                return
            }
            if (end == rowTail && rowTail < rowCols.size) {
                rowCols[end] = column
                rowEnd[row] = end + 1
                rowTail = end + 1
                rowLive++
                return
            }
        }
        val newLen = len + 1
        val pad = maxOf(4, newLen shr 1)
        val reserve = newLen + pad
        ensureRowSpace(reserve)
        val newStart = rowTail
        if (len > 0) {
            val oldStart = rowStart[row]
            val oldEnd = rowEnd[row]
            rowCols.copyInto(rowCols, newStart, oldStart, oldEnd)
            rowCols.fill(-1, oldStart, oldEnd)
        }
        rowCols[newStart + len] = column
        rowCols.fill(-1, newStart + newLen, newStart + reserve)
        rowStart[row] = newStart
        rowEnd[row] = newStart + newLen
        rowTail = newStart + reserve
        rowLive++
    }

    private fun ensureColSpace(needed: Int) {
        if (colTail.toLong() + needed <= colRows.size) return
        val minRequired = colLive.toLong() + needed
        if (minRequired <= colRows.size / 2) {
            compactColumns()
            return
        }
        val newCap = growCapacity(colRows.size, minRequired)
        val newRows = IntArray(newCap)
        val newVals = DoubleArray(newCap)
        colTail = packLines(colStart, colEnd) { write, start, end ->
            colRows.copyInto(newRows, write, start, end)
            colVals.copyInto(newVals, write, start, end)
        }
        colRows = newRows
        colVals = newVals
    }

    // Lays the live lines out without gaps in the array [copied] writes to and returns the new tail.
    private inline fun packLines(
        starts: IntArray,
        ends: IntArray,
        copied: (write: Int, start: Int, end: Int) -> Unit,
    ): Int {
        var write = 0
        for (line in 0 until n) {
            val start = starts[line]
            val end = ends[line]
            if (end == start) {
                starts[line] = 0
                ends[line] = 0
            } else {
                copied(write, start, end)
                starts[line] = write
                write += end - start
                ends[line] = write
            }
        }
        return write
    }

    private fun compactColumns() {
        val vals = colVals
        colTail = compactLines(colRows, colStart, colEnd, colTail) { write, read, len ->
            vals.copyInto(vals, write, read, read + len)
        }
    }

    // Closes the gaps between the lines packed in [entries] and returns the new tail. Each live line's first entry
    // is parked in scratch and replaced by a marker naming the line. [moved] shifts any parallel array the same way.
    private inline fun compactLines(
        entries: IntArray,
        starts: IntArray,
        ends: IntArray,
        tail: Int,
        moved: (write: Int, read: Int, len: Int) -> Unit,
    ): Int {
        for (line in 0 until n) {
            val start = starts[line]
            if (ends[line] == start) {
                starts[line] = 0
                ends[line] = 0
            } else {
                compactScratch[line] = entries[start]
                entries[start] = -(line + 2)
            }
        }
        var read = 0
        var write = 0
        while (read < tail) {
            val marker = entries[read]
            if (marker == -1) {
                read++
                continue
            }
            val line = -(marker + 2)
            val len = ends[line] - starts[line]
            entries[read] = compactScratch[line]
            starts[line] = write
            if (write != read) {
                entries.copyInto(entries, write, read, read + len)
                moved(write, read, len)
            }
            write += len
            ends[line] = write
            read += len
        }
        return write
    }

    private fun ensureRowSpace(needed: Int) {
        if (rowTail.toLong() + needed <= rowCols.size) return
        val minRequired = rowLive.toLong() + needed
        if (minRequired <= rowCols.size / 2) {
            compactRows()
            return
        }
        val newCap = growCapacity(rowCols.size, minRequired)
        val newCols = IntArray(newCap)
        rowTail = packLines(rowStart, rowEnd) { write, start, end -> rowCols.copyInto(newCols, write, start, end) }
        rowCols = newCols
    }

    private fun compactRows() {
        rowTail = compactLines(rowCols, rowStart, rowEnd, rowTail) { _, _, _ -> }
    }

    private fun initialCapacity(totalNnz: Int): Int {
        val desired = maxOf(totalNnz.toLong() * 2L, n.toLong() * 2L, 16L)
        return minOf(desired, MAX_PACKED_ARRAY_SIZE.toLong()).toInt()
    }

    private fun growCapacity(currentSize: Int, minRequired: Long): Int {
        val desired = maxOf(currentSize.toLong() * 2L, minRequired * 2L, 16L)
        return minOf(desired, MAX_PACKED_ARRAY_SIZE.toLong()).toInt()
    }
}

private const val MAX_PACKED_ARRAY_SIZE = Int.MAX_VALUE - 8

private fun hasFreeSlots(array: IntArray, start: Int, count: Int): Boolean {
    for (k in 0 until count) {
        if (array[start + k] != -1) return false
    }
    return true
}
