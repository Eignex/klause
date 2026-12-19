package com.eignex.klause.simplex.basis

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class SparseCscMatrixTest {
    @Test
    fun `wrap rejects nonmonotonic pointers and unsorted or out of range rows`() {
        assertFailsWith<IllegalArgumentException> {
            SparseCscMatrix.wrap(2, 1, intArrayOf(1, 1), IntArray(1), DoubleArray(1))
        }
        assertFailsWith<IllegalArgumentException> {
            SparseCscMatrix.wrap(2, 1, intArrayOf(0, 2), intArrayOf(1, 0), doubleArrayOf(1.0, 2.0))
        }
        assertFailsWith<IllegalArgumentException> {
            SparseCscMatrix.wrap(2, 1, intArrayOf(0, 2), intArrayOf(0, 0), doubleArrayOf(1.0, 2.0))
        }
        assertFailsWith<IllegalArgumentException> {
            SparseCscMatrix.wrap(2, 1, intArrayOf(0, 1), intArrayOf(2), doubleArrayOf(1.0))
        }
    }

    @Test
    fun `ofTriplets sorts within columns and sums duplicate coordinates`() {
        val matrix = SparseCscMatrix.ofTriplets(
            rows = 3,
            cols = 2,
            rowIndices = intArrayOf(2, 0, 2, 1),
            colIndices = intArrayOf(0, 0, 0, 1),
            values = doubleArrayOf(3.0, 1.0, 4.0, -2.0),
        )

        assertEquals(3, matrix.nnz)
        assertEquals(1.0, matrix[0, 0])
        assertEquals(0.0, matrix[1, 0])
        assertEquals(7.0, matrix[2, 0])
        assertEquals(-2.0, matrix[1, 1])
    }

    @Test
    fun `transpose preserves sorted column structure and entries`() {
        val matrix = SparseCscMatrix.ofColumns(
            rows = 3,
            cols = 2,
            columns = listOf(listOf(2 to 5.0, 0 to 1.0), listOf(1 to -3.0, 0 to 2.0)),
        )

        val transposed = matrix.transpose()

        assertEquals(2, transposed.rows)
        assertEquals(3, transposed.cols)
        assertEquals(1.0, transposed[0, 0])
        assertEquals(2.0, transposed[1, 0])
        assertEquals(-3.0, transposed[1, 1])
        assertEquals(5.0, transposed[0, 2])
        assertEquals(0.0, transposed[0, 1])
    }

    @Test
    fun `column arithmetic helpers dot axpy and scatter match stored entries`() {
        val matrix = SparseCscMatrix.ofColumns(
            rows = 4,
            cols = 2,
            columns = listOf(listOf(1 to 2.0, 3 to -4.0), listOf(0 to 5.0, 2 to 1.5)),
        )
        val dense = doubleArrayOf(10.0, 3.0, 2.0, -1.0)
        val axpyTarget = doubleArrayOf(1.0, 2.0, 3.0, 4.0)
        val scatterTarget = DoubleArray(4)

        val dot = matrix.dotColumn(0, dense)
        matrix.axpyColumn(2.0, 1, axpyTarget)
        matrix.scatterColumn(0, scatterTarget)

        assertEquals(10.0, dot)
        assertContentEquals(doubleArrayOf(11.0, 2.0, 6.0, 4.0), axpyTarget)
        assertContentEquals(doubleArrayOf(0.0, 2.0, 0.0, -4.0), scatterTarget)
    }

    @Test
    fun `fromColumnEntries canonicalizes unsorted and duplicate column entries`() {
        val matrix = SparseCscMatrix.fromColumnEntries(
            rows = 3,
            cols = 2,
            colPointers = intArrayOf(0, 3, 5),
            rowIndices = intArrayOf(2, 0, 2, 1, 0),
            values = doubleArrayOf(3.0, 1.0, 4.0, -2.0, 5.0),
        )

        assertEquals(4, matrix.nnz)
        assertEquals(1.0, matrix[0, 0])
        assertEquals(7.0, matrix[2, 0])
        assertEquals(5.0, matrix[0, 1])
        assertEquals(-2.0, matrix[1, 1])
    }
}
