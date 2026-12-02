package com.eignex.klause.simplex.basis

import com.eignex.koblas.DenseVector
import com.eignex.koblas.KoblasEngine
import com.eignex.koblas.SparseMatrix
import kotlin.test.Test
import kotlin.test.assertEquals

class ColumnViewsTest {
    @Test
    fun `a served view reads coefficients written after it was served`() {
        val matrix = SparseMatrix.wrap(3, 2, intArrayOf(0, 1, 3), intArrayOf(2, 0, 1), doubleArrayOf(5.0, 2.0, -3.0))
        val views = ColumnViews(matrix)
        val dense = DenseVector.wrap(doubleArrayOf(1.0, 10.0, 100.0))
        views[1]

        matrix.values[2] = 4.0
        val actual = KoblasEngine.scalar.dot(views[1], dense)

        assertEquals(2.0 * 1.0 + 4.0 * 10.0, actual)
    }
}
