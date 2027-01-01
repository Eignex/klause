package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.linalg.SparseMatrix

// Matrix arrays are immutable inputs; factors and mutable solve vectors stay with each numerical owner.
@InternalKlauseApi
class SimplexMatrixView(
    val numerical: LpScalingView,
    val columns: SparseMatrix,
    val rowPtr: IntArray,
    val rowCols: IntArray,
    val rowVals: DoubleArray,
    val rowMaxAbs: DoubleArray,
    val maxColNnz: Int,
)
