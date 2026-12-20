package com.eignex.util.linalg

/** Read-only matrix contract with a fixed logical shape. */
interface Matrix {
    /** Number of rows. */
    val rows: Int

    /** Number of columns. */
    val cols: Int

    /** Entry at ([row], [col]). Throws [IndexOutOfBoundsException] outside the shape. */
    operator fun get(row: Int, col: Int): Double

    /** Materialises into a fresh `Array<DoubleArray>` of rows, independent of the internal storage. */
    fun toArray(): Array<DoubleArray> = Array(rows) { i -> DoubleArray(cols) { j -> get(i, j) } }
}

/**
 * Visits stored entries as `(row, col, value)` in column-major order with ascending rows per column.
 * [SparseMatrix] visits only stored positions; other implementations visit every entry.
 */
inline fun Matrix.forEachStored(action: (row: Int, col: Int, value: Double) -> Unit) {
    if (rows == 0 || cols == 0) return
    when (this) {
        is DenseMatrix -> {
            val data = values
            for (j in 0 until cols) {
                var p = offset + j * leadingDimension
                for (i in 0 until rows) action(i, j, data[p++])
            }
        }

        is SparseMatrix -> for (j in 0 until cols) forEachInColumn(j) { i, v -> action(i, j, v) }

        else -> for (j in 0 until cols) for (i in 0 until rows) action(i, j, this[i, j])
    }
}

/**
 * Returns an independent copy of the logical entries. Sparse matrices retain their CSC pattern;
 * dense views and custom matrices produce owning dense storage.
 */
fun Matrix.copy(): Matrix = when (this) {
    is DenseMatrix -> copy()
    is SparseMatrix -> copy()
    else -> DenseMatrix.wrap(
        rows,
        cols,
        DoubleArray(DenseMatrix.entryCount(rows, cols)) { k -> this[k % rows, k / rows] },
    )
}

/** Returns a fresh transposed matrix, preserving sparse CSC storage for [SparseMatrix]. */
fun Matrix.transpose(): Matrix = when (this) {
    is DenseMatrix -> transpose()
    is SparseMatrix -> transpose()
    else -> {
        val out = DoubleArray(DenseMatrix.entryCount(cols, rows))
        for (j in 0 until cols) {
            for (i in 0 until rows) out[j + i * cols] = this[i, j]
        }
        DenseMatrix.wrap(cols, rows, out)
    }
}
