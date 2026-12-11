package com.eignex.klause.simplex.basis

import com.eignex.koblas.SparseMatrix

// Owners share immutable coefficient bytes and allocate their own numerical scratch.
internal class BasisSource private constructor(
    val pointers: IntArray,
    val rows: IntArray,
    val matrix: SparseMatrix,
) {
    val values = matrix.values

    constructor(matrix: SparseMatrix) : this(
        matrix.rows, matrix.cols, matrix.copyColumnPointers(), matrix.copyRowIndices(), matrix.values.copyOf(),
    )

    private constructor(
        rowCount: Int, columnCount: Int, pointers: IntArray, rows: IntArray, values: DoubleArray,
    ) : this(pointers, rows, SparseMatrix.wrap(rowCount, columnCount, pointers, rows, values))

    companion object {
        // The owner supplies the same CSC layout it uses for pricing and keeps its coefficients immutable.
        fun borrowImmutable(matrix: SparseMatrix, pointers: IntArray, rows: IntArray): BasisSource =
            BasisSource(pointers, rows, matrix)
    }
}
