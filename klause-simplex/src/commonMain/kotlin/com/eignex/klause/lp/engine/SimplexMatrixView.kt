package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.linalg.SparseMatrix

// Matrix arrays are immutable inputs; factors and mutable solve vectors stay with each numerical owner.
@InternalKlauseApi
class SimplexMatrixView(
    numerical: LpScalingView,
    val columns: SparseMatrix,
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: DoubleArray,
    val rowPtr: IntArray,
    val rowCols: IntArray,
    val rowVals: DoubleArray,
    val rowMaxAbs: DoubleArray,
    val maxColNnz: Int,
) {
    private val sourcePointers = numerical.colPtr
    private val sourceRows = numerical.rowIdx
    private val sourceValues = numerical.colVal

    fun matches(numerical: LpScalingView): Boolean =
        numerical.colPtr === sourcePointers && numerical.rowIdx === sourceRows &&
            numerical.colVal === sourceValues && columns.rows == numerical.m && columns.cols == numerical.numVars
}
