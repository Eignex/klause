package com.eignex.klause.simplex.basis

// Captured coefficients are immutable; owners share these bytes but allocate their own numerical scratch.
internal class BasisSource(matrix: SparseCscMatrix) {
    val pointers = matrix.copyColumnPointers()
    val rows = matrix.copyRowIndices()
    val values = matrix.values.copyOf()
    val matrix = SparseCscMatrix.wrap(matrix.rows, matrix.cols, pointers, rows, values)
}
