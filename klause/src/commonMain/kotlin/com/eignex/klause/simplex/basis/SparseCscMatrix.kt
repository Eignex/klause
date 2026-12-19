package com.eignex.klause.simplex.basis

import com.eignex.util.arrays.binarySearchInt

// Validated zero-based compressed sparse column matrix with strictly ascending row indices per column.
internal class SparseCscMatrix private constructor(
    val rows: Int,
    val cols: Int,
    private val colPointers: IntArray,
    private val rowIndices: IntArray,
    val values: DoubleArray,
) {
    val nnz: Int get() = colPointers[cols]

    // Borrowed read-only views for internal basis and simplex indexing without copying CSC structure.
    internal val rawColumnPointers: IntArray get() = colPointers
    internal val rawRowIndices: IntArray get() = rowIndices

    fun copyColumnPointers(): IntArray = colPointers.copyOf()

    fun copyRowIndices(): IntArray = rowIndices.copyOf()

    fun copyOwned(): SparseCscMatrix = SparseCscMatrix(
        rows,
        cols,
        colPointers.copyOf(),
        rowIndices.copyOf(),
        values.copyOf(),
    )

    operator fun get(row: Int, col: Int): Double {
        require(row in 0 until rows && col in 0 until cols) {
            "index ($row, $col) outside ${rows}x$cols"
        }
        val found = rowIndices.binarySearchInt(row, colPointers[col], colPointers[col + 1])
        return if (found < 0) 0.0 else values[found]
    }

    inline fun forEachInColumn(col: Int, action: (row: Int, value: Double) -> Unit) {
        require(col in 0 until cols) { "column $col outside [0, $cols)" }
        for (k in colPointers[col] until colPointers[col + 1]) {
            action(rowIndices[k], values[k])
        }
    }

    fun columnStart(col: Int): Int = colPointers[col]

    fun columnEnd(col: Int): Int = colPointers[col + 1]

    fun rowIndexAt(position: Int): Int = rowIndices[position]

    fun dotColumn(col: Int, dense: DoubleArray): Double {
        var sum = 0.0
        for (k in colPointers[col] until colPointers[col + 1]) {
            sum += values[k] * dense[rowIndices[k]]
        }
        return sum
    }

    fun axpyColumn(alpha: Double, col: Int, destination: DoubleArray) {
        if (alpha == 0.0) return
        for (k in colPointers[col] until colPointers[col + 1]) {
            destination[rowIndices[k]] += alpha * values[k]
        }
    }

    fun scatterColumn(col: Int, destination: DoubleArray) {
        for (k in colPointers[col] until colPointers[col + 1]) {
            destination[rowIndices[k]] = values[k]
        }
    }

    fun transpose(): SparseCscMatrix {
        val total = nnz
        val tPointers = IntArray(rows + 1)
        for (k in 0 until total) tPointers[rowIndices[k] + 1]++
        for (i in 0 until rows) tPointers[i + 1] += tPointers[i]
        val cursor = tPointers.copyOf()
        val tRows = IntArray(total)
        val tValues = DoubleArray(total)
        for (j in 0 until cols) {
            for (k in colPointers[j] until colPointers[j + 1]) {
                val at = cursor[rowIndices[k]]++
                tRows[at] = j
                tValues[at] = values[k]
            }
        }
        return SparseCscMatrix(cols, rows, tPointers, tRows, tValues)
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is SparseCscMatrix || rows != other.rows || cols != other.cols || nnz != other.nnz) return false
        if (!colPointers.contentEquals(other.colPointers)) return false
        for (k in 0 until nnz) {
            if (rowIndices[k] != other.rowIndices[k] || values[k] != other.values[k]) return false
        }
        return true
    }

    override fun hashCode(): Int {
        var result = 31 * rows + cols
        result = 31 * result + colPointers.contentHashCode()
        for (k in 0 until nnz) {
            result = 31 * result + rowIndices[k]
            val value = values[k]
            result = 31 * result + (if (value == 0.0) 0.0 else value).hashCode()
        }
        return result
    }

    companion object {
        fun wrap(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): SparseCscMatrix {
            require(rows >= 0 && cols >= 0) { "matrix shape must be nonnegative, got ${rows}x$cols" }
            require(colPointers.size == cols + 1) {
                "column pointers length ${colPointers.size} must equal cols + 1 (${cols + 1})"
            }
            require(colPointers[0] == 0) { "column pointers must start at 0, got ${colPointers[0]}" }
            val total = colPointers[cols]
            require(total >= 0 && total <= rowIndices.size && total <= values.size) {
                "nnz $total exceeds rowIndices (${rowIndices.size}) or values (${values.size})"
            }
            for (j in 0 until cols) {
                val start = colPointers[j]
                val end = colPointers[j + 1]
                require(end >= start) { "column pointers must be nondecreasing at column $j" }
                var previous = -1
                for (k in start until end) {
                    val row = rowIndices[k]
                    require(row in 0 until rows) { "row index $row outside [0, $rows) in column $j" }
                    require(row > previous) { "row indices must be strictly ascending in column $j" }
                    previous = row
                }
            }
            return SparseCscMatrix(rows, cols, colPointers, rowIndices, values)
        }

        fun fromColumnEntries(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): SparseCscMatrix {
            val total = validateHeader(rows, cols, colPointers, rowIndices, values)
            if (isCanonicalColumns(rows, cols, colPointers, rowIndices)) {
                return SparseCscMatrix(rows, cols, colPointers, rowIndices, values)
            }
            return canonicalizeColumns(rows, cols, total, colPointers, rowIndices, values)
        }

        private fun validateHeader(
            rows: Int,
            cols: Int,
            colPointers: IntArray,
            rowIndices: IntArray,
            values: DoubleArray,
        ): Int {
            require(rows >= 0 && cols >= 0) { "matrix shape must be nonnegative, got ${rows}x$cols" }
            require(colPointers.size == cols + 1) {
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
                require(end >= start) { "column pointers must be nondecreasing at column $j" }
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
        ): SparseCscMatrix {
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
            return SparseCscMatrix(
                rows,
                cols,
                outPointers,
                if (out == total) rowIndices else rowIndices.copyOf(out),
                if (out == total) values else values.copyOf(out),
            )
        }

        fun ofTriplets(
            rows: Int,
            cols: Int,
            rowIndices: IntArray,
            colIndices: IntArray,
            values: DoubleArray,
        ): SparseCscMatrix {
            require(rows >= 0 && cols >= 0) { "matrix shape must be nonnegative, got ${rows}x$cols" }
            require(rowIndices.size == colIndices.size && rowIndices.size == values.size) {
                "triplet array lengths differ"
            }
            val count = values.size
            val pointers = IntArray(cols + 1)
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
            for (k in 0 until count) {
                val at = cursor[colIndices[k]]++
                sortedRows[at] = rowIndices[k]
                sortedVals[at] = values[k]
            }
            val outPointers = IntArray(cols + 1)
            var out = 0
            for (j in 0 until cols) {
                val start = pointers[j]
                val end = pointers[j + 1]
                sortColumn(sortedRows, sortedVals, start, end)
                var k = start
                while (k < end) {
                    val row = sortedRows[k]
                    var sum = sortedVals[k++]
                    while (k < end && sortedRows[k] == row) sum += sortedVals[k++]
                    sortedRows[out] = row
                    sortedVals[out] = sum
                    out++
                }
                outPointers[j + 1] = out
            }
            return SparseCscMatrix(
                rows,
                cols,
                outPointers,
                if (out == count) sortedRows else sortedRows.copyOf(out),
                if (out == count) sortedVals else sortedVals.copyOf(out),
            )
        }

        fun ofColumns(
            rows: Int,
            cols: Int,
            columns: List<List<Pair<Int, Double>>>,
        ): SparseCscMatrix {
            require(rows >= 0 && cols >= 0) { "matrix shape must be nonnegative, got ${rows}x$cols" }
            require(columns.size == cols) { "expected $cols columns, got ${columns.size}" }
            var total = 0
            for (column in columns) total += column.size
            val colPointers = IntArray(cols + 1)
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
            return SparseCscMatrix(
                rows,
                cols,
                colPointers,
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
            if (end - start <= INSERTION_SORT_LIMIT) {
                insertionSort(rows, values, start, end)
                return
            }
            quickSort(rows, values, start, end - 1)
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

        private fun quickSort(rows: IntArray, values: DoubleArray, lo: Int, hi: Int) {
            var left = lo
            var right = hi
            val pivot = rows[(lo + hi) ushr 1]
            while (left <= right) {
                while (rows[left] < pivot) left++
                while (rows[right] > pivot) right--
                if (left <= right) {
                    val tr = rows[left]
                    rows[left] = rows[right]
                    rows[right] = tr
                    val tv = values[left]
                    values[left] = values[right]
                    values[right] = tv
                    left++
                    right--
                }
            }
            if (lo < right) {
                if (right - lo < INSERTION_SORT_LIMIT) insertionSort(rows, values, lo, right + 1)
                else quickSort(rows, values, lo, right)
            }
            if (left < hi) {
                if (hi - left < INSERTION_SORT_LIMIT) insertionSort(rows, values, left, hi + 1)
                else quickSort(rows, values, left, hi)
            }
        }

        private const val INSERTION_SORT_LIMIT = 24
    }
}
