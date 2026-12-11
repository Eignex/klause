package com.eignex.klause.lp.engine

import com.eignex.koblas.SparseMatrix
import com.eignex.koblas.UnsafeKoblasApi
import com.eignex.koblas.transpose

// Matrix arrays are immutable inputs; factors and mutable solve vectors stay with each numerical owner.
internal class SimplexMatrixView(
    numerical: LpScalingView,
    val columns: SparseMatrix,
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: DoubleArray,
    val rowView: SimplexRowView,
) {
    private val sourcePointers = numerical.colPtr
    private val sourceRows = numerical.rowIdx
    private val sourceValues = numerical.colVal

    fun matches(numerical: LpScalingView): Boolean =
        numerical.colPtr === sourcePointers && numerical.rowIdx === sourceRows &&
            numerical.colVal === sourceValues && columns.rows == numerical.m && columns.cols == numerical.numVars
}

// The transposition owns fresh storage. Consumers borrow its arrays without mutating them.
@OptIn(UnsafeKoblasApi::class)
internal class SimplexRowView(columns: SparseMatrix) {
    private val transpose = columns.transpose()
    val offsets = transpose.colPointers
    val columnIndices = transpose.rowIndices
    val values = transpose.values
}
