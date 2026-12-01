package com.eignex.klause.simplex.basis

import com.eignex.koblas.SparseMatrix
import com.eignex.koblas.SparseVector

// A column view reads its owner's current arrays, so one view per column serves the owner's lifetime and
// column kernels in pricing and quality loops never build a view per call. Views are made on first use.
internal class ColumnViews(private val matrix: SparseMatrix) {
    private val views = arrayOfNulls<SparseVector>(matrix.cols)

    operator fun get(column: Int): SparseVector =
        views[column] ?: matrix.columnView(column).also { views[column] = it }
}
