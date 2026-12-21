package com.eignex.util.linalg

import com.eignex.util.arrays.binarySearchInt

/**
 * Validated zero-based compressed sparse column (CSC) matrix with strictly ascending row indices
 * within each column.
 *
 * The sparsity pattern is fixed after construction; [values] may be updated in place without
 * rebuilding the structure. [colPointers] and [rowIndices] are live zero-copy backing arrays — do
 * not mutate them. Trailing buffer capacity beyond [nnz] is permitted in [rowIndices] and [values].
 *
 * @property rows number of rows.
 * @property cols number of columns.
 * @property colPointers column start offsets of length `cols + 1`. Do not mutate.
 * @property rowIndices row positions parallel to [values] in `0 until nnz`. Do not mutate.
 * @property values stored coefficients in `0 until nnz`.
 */
class SparseMatrix private constructor(
    override val rows: Int,
    override val cols: Int,
    val colPointers: IntArray,
    val rowIndices: IntArray,
    val values: DoubleArray,
) : Matrix {
    /** Number of stored entries. */
    val nnz: Int get() = colPointers[cols]

    /** Returns an independent copy of the column pointer array (length `cols + 1`). */
    fun copyColumnPointers(): IntArray = colPointers.copyOf()

    /** Returns an independent copy of the active row indices (length [nnz]). */
    fun copyRowIndices(): IntArray = rowIndices.copyOf(nnz)

    /** Returns an independent copy of this matrix trimmed to [nnz]. */
    fun copy(): SparseMatrix = SparseMatrix(
        rows,
        cols,
        colPointers.copyOf(),
        rowIndices.copyOf(nnz),
        values.copyOf(nnz),
    )

    override fun get(row: Int, col: Int): Double {
        requireInBounds(row, col, rows, cols)
        val found = rowIndices.binarySearchInt(row, colPointers[col], colPointers[col + 1])
        return if (found < 0) 0.0 else values[found]
    }

    override fun toArray(): Array<DoubleArray> {
        val out = Array(rows) { DoubleArray(cols) }
        for (j in 0 until cols) forEachInColumn(j) { row, value -> out[row][j] = value }
        return out
    }

    /** Visits stored entries of [col] as `(row, value)` in ascending row order. */
    inline fun forEachInColumn(col: Int, action: (row: Int, value: Double) -> Unit) {
        if (col !in 0 until cols) throw IndexOutOfBoundsException("column $col outside [0,$cols)")
        for (k in colPointers[col] until colPointers[col + 1]) {
            action(rowIndices[k], values[k])
        }
    }

    /** Start offset of [col] in [rowIndices] and [values]. */
    fun columnStart(col: Int): Int {
        requireInBounds(col, cols)
        return colPointers[col]
    }

    /** Exclusive end offset of [col] in [rowIndices] and [values]. */
    fun columnEnd(col: Int): Int {
        requireInBounds(col, cols)
        return colPointers[col + 1]
    }

    /** Row index at storage [position]. */
    fun rowIndexAt(position: Int): Int {
        requireInBounds(position, nnz)
        return rowIndices[position]
    }

    /** Returns the dot product of stored entries in [col] against [dense]. */
    fun dotColumn(col: Int, dense: DoubleArray): Double {
        var sum = 0.0
        forEachInColumn(col) { row, value -> sum += value * dense[row] }
        return sum
    }

    /** Adds `alpha * column(col)` into [destination]; zero [alpha] is a no-op. */
    fun axpyColumn(alpha: Double, col: Int, destination: DoubleArray) {
        if (alpha == 0.0) return
        writeColumn(col, destination) { row, value -> destination[row] += alpha * value }
    }

    /** Writes stored entries of [col] into [destination], leaving absent rows untouched. */
    fun scatterColumn(col: Int, destination: DoubleArray) {
        writeColumn(col, destination) { row, value -> destination[row] = value }
    }

    private inline fun writeColumn(col: Int, destination: DoubleArray, write: (Int, Double) -> Unit) {
        if (destination !== values) {
            forEachInColumn(col, write)
        } else {
            val start = columnStart(col)
            val snapshot = values.copyOfRange(start, columnEnd(col))
            for (i in snapshot.indices) write(rowIndices[start + i], snapshot[i])
        }
    }

    /** Returns a fresh transposed CSC matrix preserving stored zeros and ascending row order. */
    fun transpose(): SparseMatrix {
        val total = nnz
        val tPointers = IntArray(pointerCount(rows))
        for (k in 0 until total) tPointers[rowIndices[k] + 1]++
        // Each cursor starts at its column's first entry and finishes at its exclusive end.
        // Store it one slot to the right so the finished cursors are the CSC pointers.
        var offset = 0
        for (i in 1..rows) {
            val count = tPointers[i]
            tPointers[i] = offset
            offset += count
        }
        val tRows = IntArray(total)
        val tValues = DoubleArray(total)
        for (j in 0 until cols) {
            for (k in colPointers[j] until colPointers[j + 1]) {
                val at = tPointers[rowIndices[k] + 1]++
                tRows[at] = j
                tValues[at] = values[k]
            }
        }
        return SparseMatrix(cols, rows, tPointers, tRows, tValues)
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is SparseMatrix || rows != other.rows || cols != other.cols || nnz != other.nnz) return false
        if (!colPointers.contentEquals(other.colPointers)) return false
        for (k in 0 until nnz) {
            if (rowIndices[k] != other.rowIndices[k] || values[k].toBits() != other.values[k].toBits()) return false
        }
        return true
    }

    override fun hashCode(): Int {
        var result = 31 * rows + cols
        result = 31 * result + colPointers.contentHashCode()
        for (k in 0 until nnz) {
            result = 31 * result + rowIndices[k]
            result = 31 * result + values[k].hashCode()
        }
        return result
    }

    override fun toString(): String = "SparseMatrix(${rows}x$cols, nnz=$nnz)"

    /** Factories for validated CSC sparse matrices. */
    companion object {
        /**
         * Wraps pre-validated CSC arrays without copying. Row indices within each column must be
         * strictly ascending and within `0 until rows`.
         */
        fun wrap(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): SparseMatrix {
            validateHeader(rows, cols, colPointers, rowIndices, values)
            require(isCanonicalColumns(rows, cols, colPointers, rowIndices)) {
                "row indices must be strictly ascending in each column"
            }
            return SparseMatrix(rows, cols, colPointers, rowIndices, values)
        }

        /**
         * Builds a canonical CSC matrix from pre-grouped column buckets, wrapping without copying when
         * already canonical and sorting/summing duplicates in place otherwise.
         */
        fun fromColumnEntries(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): SparseMatrix {
            val total = validateHeader(rows, cols, colPointers, rowIndices, values)
            if (isCanonicalColumns(rows, cols, colPointers, rowIndices)) {
                return SparseMatrix(rows, cols, colPointers, rowIndices, values)
            }
            // Compacting duplicate rows can overwrite the start of a later column.
            val pointers = if (colPointers === rowIndices) colPointers.copyOf() else colPointers
            return canonicalizeColumns(rows, cols, total, pointers, rowIndices, values)
        }

        /**
         * Builds a CSC matrix from parallel coordinate (triplet) arrays in any order, sorting rows
         * per column and summing duplicate coordinates.
         */
        fun ofTriplets(
            rows: Int,
            cols: Int,
            rowIndices: IntArray,
            colIndices: IntArray,
            values: DoubleArray,
        ): SparseMatrix {
            requireNonNegativeShape(rows, cols)
            require(rowIndices.size == colIndices.size && rowIndices.size == values.size) {
                "triplet array lengths differ"
            }
            val count = values.size
            val pointers = IntArray(pointerCount(cols))
            for (k in 0 until count) {
                val r = rowIndices[k]
                val c = colIndices[k]
                require(r in 0 until rows) { "row index $r outside [0, $rows)" }
                require(c in 0 until cols) { "column index $c outside [0, $cols)" }
                pointers[c + 1]++
            }
            for (j in 0 until cols) pointers[j + 1] += pointers[j]
            val cursor = pointers.copyOf()
            val sortedRows = IntArray(count)
            val sortedVals = DoubleArray(count)
            var canonical = true
            for (k in 0 until count) {
                val col = colIndices[k]
                val row = rowIndices[k]
                val at = cursor[col]++
                if (canonical && at > pointers[col] && sortedRows[at - 1] >= row) canonical = false
                sortedRows[at] = row
                sortedVals[at] = values[k]
            }
            if (canonical) return SparseMatrix(rows, cols, pointers, sortedRows, sortedVals)
            return canonicalizeColumns(rows, cols, count, pointers, sortedRows, sortedVals)
        }

        /**
         * Builds a CSC matrix from column-major `(row, value)` lists in any order, sorting rows
         * per column and summing duplicate coordinates.
         */
        fun ofColumns(
            rows: Int,
            cols: Int,
            columns: List<List<Pair<Int, Double>>>,
        ): SparseMatrix {
            requireNonNegativeShape(rows, cols)
            require(columns.size == cols) { "expected $cols columns, got ${columns.size}" }
            val pointerSize = pointerCount(cols)
            var total = 0
            for (column in columns) {
                require(column.size <= Int.MAX_VALUE - total) { "Too many entries for a single array" }
                total += column.size
            }
            val colPointers = IntArray(pointerSize)
            val rowIndices = IntArray(total)
            val values = DoubleArray(total)
            var out = 0
            for (j in 0 until cols) {
                val entries = columns[j]
                val start = out
                for ((row, value) in entries) {
                    require(row in 0 until rows) { "row index $row outside [0, $rows) in column $j" }
                    rowIndices[out] = row
                    values[out] = value
                    out++
                }
                sortColumn(rowIndices, values, start, out)
                var write = start
                var read = start
                while (read < out) {
                    val row = rowIndices[read]
                    var sum = values[read++]
                    while (read < out && rowIndices[read] == row) sum += values[read++]
                    rowIndices[write] = row
                    values[write] = sum
                    write++
                }
                out = write
                colPointers[j + 1] = out
            }
            return SparseMatrix(
                rows,
                cols,
                colPointers,
                if (out == total) rowIndices else rowIndices.copyOf(out),
                if (out == total) values else values.copyOf(out),
            )
        }

        private fun pointerCount(cols: Int): Int {
            require(cols < Int.MAX_VALUE) { "Too many columns for a single pointer array" }
            return cols + 1
        }

        private fun validateHeader(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): Int {
            requireNonNegativeShape(rows, cols)
            require(colPointers.size == pointerCount(cols)) {
                "column pointers length ${colPointers.size} must equal cols + 1 (${cols + 1})"
            }
            require(colPointers[0] == 0) { "column pointers must start at 0, got ${colPointers[0]}" }
            val total = colPointers[cols]
            require(total >= 0 && total <= rowIndices.size && total <= values.size) {
                "nnz $total exceeds rowIndices (${rowIndices.size}) or values (${values.size})"
            }
            return total
        }

        private fun isCanonicalColumns(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
        ): Boolean {
            var canonical = true
            for (j in 0 until cols) {
                val start = colPointers[j]
                val end = colPointers[j + 1]
                require(end in start..colPointers[cols]) { "column pointers must be nondecreasing at column $j" }
                var previous = -1
                for (k in start until end) {
                    val row = rowIndices[k]
                    require(row in 0 until rows) { "row index $row outside [0, $rows) in column $j" }
                    if (row <= previous) canonical = false
                    previous = row
                }
            }
            return canonical
        }

        @Suppress("LongParameterList")
        private fun canonicalizeColumns(
            rows: Int,
            cols: Int,
            total: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): SparseMatrix {
            val outPointers = IntArray(cols + 1)
            var out = 0
            for (j in 0 until cols) {
                val start = colPointers[j]
                val end = colPointers[j + 1]
                sortColumn(rowIndices, values, start, end)
                var k = start
                while (k < end) {
                    val row = rowIndices[k]
                    var sum = values[k++]
                    while (k < end && rowIndices[k] == row) sum += values[k++]
                    rowIndices[out] = row
                    values[out] = sum
                    out++
                }
                outPointers[j + 1] = out
            }
            return SparseMatrix(
                rows,
                cols,
                outPointers,
                if (out == total) rowIndices else rowIndices.copyOf(out),
                if (out == total) values else values.copyOf(out),
            )
        }

        private fun sortColumn(rows: IntArray, values: DoubleArray, start: Int, end: Int) {
            if (end - start <= 1) return
            var sorted = true
            for (k in start + 1 until end) {
                if (rows[k] < rows[k - 1]) {
                    sorted = false
                    break
                }
            }
            if (sorted) return
            val depthLimit = 2 * (Int.SIZE_BITS - (end - start).countLeadingZeroBits())
            quickSort(rows, values, start, end - 1, depthLimit)
        }

        private fun insertionSort(rows: IntArray, values: DoubleArray, start: Int, end: Int) {
            for (i in start + 1 until end) {
                val r = rows[i]
                val v = values[i]
                var j = i - 1
                while (j >= start && rows[j] > r) {
                    rows[j + 1] = rows[j]
                    values[j + 1] = values[j]
                    j--
                }
                rows[j + 1] = r
                values[j + 1] = v
            }
        }

        private fun quickSort(rows: IntArray, values: DoubleArray, lo: Int, hi: Int, depth: Int) {
            if (hi - lo < INSERTION_SORT_LIMIT) return insertionSort(rows, values, lo, hi + 1)
            // Repeatedly unbalanced partitions can exhaust the stack. Finish in place in O(n log n).
            if (depth == 0) return heapSort(rows, values, lo, hi + 1)
            var left = lo
            var right = hi
            val pivot = rows[(lo + hi) ushr 1]
            while (left <= right) {
                while (rows[left] < pivot) left++
                while (rows[right] > pivot) right--
                if (left <= right) {
                    swap(rows, values, left, right)
                    left++
                    right--
                }
            }
            if (lo < right) quickSort(rows, values, lo, right, depth - 1)
            if (left < hi) quickSort(rows, values, left, hi, depth - 1)
        }

        private fun heapSort(rows: IntArray, values: DoubleArray, start: Int, end: Int) {
            fun siftDown(root: Int, size: Int) {
                var parent = root
                while (parent < size / 2) {
                    var child = 2 * parent + 1
                    if (child + 1 < size && rows[start + child] < rows[start + child + 1]) child++
                    if (rows[start + parent] >= rows[start + child]) break
                    swap(rows, values, start + parent, start + child)
                    parent = child
                }
            }

            val size = end - start
            for (root in size / 2 - 1 downTo 0) siftDown(root, size)
            for (last in size - 1 downTo 1) {
                swap(rows, values, start, start + last)
                siftDown(0, last)
            }
        }

        private fun swap(rows: IntArray, values: DoubleArray, i: Int, j: Int) {
            val row = rows[i]
            rows[i] = rows[j]
            rows[j] = row
            val value = values[i]
            values[i] = values[j]
            values[j] = value
        }

        private const val INSERTION_SORT_LIMIT = 24
    }
}
