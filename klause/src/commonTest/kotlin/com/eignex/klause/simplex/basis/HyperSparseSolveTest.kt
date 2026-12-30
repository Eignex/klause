package com.eignex.klause.simplex.basis

import com.eignex.util.linalg.SparseMatrix
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class HyperSparseSolveTest {
    @Test
    fun `sparse traversal should reuse an edited row until its owner replaces it`() {
        val n = 6
        val matrix = BasisTriangularMatrix(SparseMatrix.ofColumns(n, n, List(n) { listOf(it to 1.0) }))
        matrix.moveOrderToLastInPlace(0)
        val suffix = BasisSlice(intArrayOf(3, 5), doubleArrayOf(4.0, -2.0))
        val prefix = JoinedBasisColumn(BasisCoefficient(0, -3.0), BasisCoefficient(1, 2.0))
        matrix[1] = JoinedBasisColumn(prefix, suffix)
        val solver = HyperSparseSolve(matrix, lower = true, unitDiagonal = false, densityThreshold = 1.0)
        val rhs = BasisWorkspace(n)
        rhs.set(1, 2.0)
        assertTrue(solver.solve(rhs, 0.0).sparse)
        val initial = matrix.segmentTraversals
        assertTrue(initial > 0)
        val fork = assertNotNull(matrix.fork({ false }, matrix.orderCopy()))

        rhs.clear()
        rhs.set(1, 4.0)
        assertTrue(solver.solve(rhs, 0.0).sparse)
        assertEquals(initial, matrix.segmentTraversals)
        assertContentEquals(doubleArrayOf(6.0, 2.0, 0.0, -8.0, 0.0, 4.0), rhs.values)

        matrix[1] = JoinedBasisColumn(BasisSlice(intArrayOf(1, 2), doubleArrayOf(1.0, -5.0)), suffix)
        rhs.clear()
        rhs.set(1, 2.0)
        solver.solve(rhs, 0.0)
        assertTrue(matrix.segmentTraversals > initial)
        assertContentEquals(doubleArrayOf(0.0, 2.0, 10.0, -8.0, 0.0, 4.0), rhs.values)
        rhs.clear()
        rhs.set(1, 2.0)
        HyperSparseSolve(fork, lower = true, unitDiagonal = false, densityThreshold = 1.0).solve(rhs, 0.0)
        assertContentEquals(doubleArrayOf(3.0, 1.0, 0.0, -4.0, 0.0, 2.0), rhs.values)
    }

    @Test
    fun `fork should keep the latest edits and isolate subsequent column replacements`() {
        val n = 129
        val matrix = BasisTriangularMatrix(SparseMatrix.ofColumns(n, n, List(n) { listOf(it to 1.0) }))
        for (j in listOf(0, 63, 64, 128)) {
            matrix[j] = BasisSlice(intArrayOf(j), doubleArrayOf(2.0))
        }
        matrix[63] = BasisSlice(intArrayOf(63), doubleArrayOf(3.0))

        val copy = assertNotNull(matrix.fork({ false }, null))
        matrix[64] = BasisSlice(intArrayOf(64), doubleArrayOf(4.0))
        copy[0] = BasisSlice(intArrayOf(0), doubleArrayOf(5.0))
        copy[65] = BasisSlice(intArrayOf(65), doubleArrayOf(6.0))

        assertEquals(2.0, matrix.entry(0, 0))
        assertEquals(1.0, matrix.entry(65, 65))
        assertEquals(5.0, copy.entry(0, 0))
        assertEquals(3.0, copy.entry(63, 63))
        assertEquals(2.0, copy.entry(64, 64))
        assertEquals(6.0, copy.entry(65, 65))
        assertEquals(2.0, copy.entry(128, 128))
    }

    @Test
    fun `scatter should retain unique touches through cancellation and repeated indices`() {
        val work = BasisWorkspace(3)
        work.set(1, 2.0)
        val slice = BasisSlice(intArrayOf(9, 1, 0, 1, 2, 9), doubleArrayOf(9.0, -2.0, 3.0, 4.0, 0.0, 9.0), 1, 4)

        work.scatter(1.0, slice, length = 2)
        work.scatter(1.0, slice, start = 2, length = 2)

        assertEquals(3, work.count)
        assertContentEquals(intArrayOf(1, 0, 2), work.indices)
        assertContentEquals(doubleArrayOf(3.0, 4.0, 0.0), work.values)
        work.clear()
        work.scatter(2.0, slice)
        assertEquals(3, work.count)
        assertContentEquals(doubleArrayOf(6.0, 4.0, 0.0), work.values)
    }

    @Test
    fun `nonfinite scatter should fail the finiteness check and leave slots clearable`() {
        for ((alpha, coefficient) in listOf(1e200 to 1e200, 1.0 to Double.NaN)) {
            val work = BasisWorkspace(2)
            val slice = BasisSlice(intArrayOf(0, 1), doubleArrayOf(1.0, coefficient))

            work.scatter(alpha, slice)

            assertFailsWith<BasisArithmeticException> { work.requireFinite() }

            work.clear()
            work.scatter(1.0, BasisSlice(intArrayOf(1), doubleArrayOf(3.0)))
            assertEquals(1, work.count)
            assertContentEquals(doubleArrayOf(0.0, 3.0), work.values)
        }
    }

    @Test
    fun `hypersparse solve should visit only dependencies and switch when support grows`() {
        for (lower in listOf(false, true)) {
            val n = 40
            val matrix = SparseMatrix.ofColumns(
                n,
                n,
                List(n) { j ->
                    buildList {
                        add(j to 2.0)
                        if (lower && j < 2) add(j + 1 to -1.0)
                        if (!lower && j > n - 3) add(j - 1 to -1.0)
                    }
                },
            )
            for (threshold in listOf(0.05, 0.2)) {
                val solver = HyperSparseSolve(matrix, lower, unitDiagonal = false, threshold)
                val work = BasisWorkspace(n)
                val root = if (lower) 0 else n - 1
                work.set(root, 8.0)

                val report = solver.solve(work, 0.0)

                assertEquals(threshold == 0.2, report.sparse)
                assertEquals(if (report.sparse) 3 else n, report.pivotVisits)
                for (i in 0 until n) {
                    var product = 0.0
                    for (j in 0 until n) product += matrix[i, j] * work.values[j]
                    assertEquals(if (i == root) 8.0 else 0.0, product)
                }
            }
        }
    }

    @Test
    fun `exact cancellation should remove output support and clear the workspace`() {
        val matrix = SparseMatrix.ofColumns(4, 4, listOf(listOf(1 to 2.0), emptyList(), emptyList(), emptyList()))
        val solver = HyperSparseSolve(matrix, lower = true, unitDiagonal = true, densityThreshold = 1.0)
        val work = BasisWorkspace(4)
        val vector = IndexedVector(4)
        vector.store(0, 1.0)
        vector.store(1, 2.0)
        vector.store(3, -0.0)
        work.load(vector)

        assertTrue(solver.solve(work, 0.0).sparse)
        work.write(vector)

        assertEquals(1, vector.count)
        assertContentEquals(doubleArrayOf(1.0, 0.0, 0.0, 0.0), vector.toDoubleArray())
        assertContentEquals(DoubleArray(4), work.values)
        assertEquals(0, work.count)
    }

    @Test
    fun `failed output mapping should clear the workspace for reuse`() {
        val work = BasisWorkspace(2)
        val vector = IndexedVector(2)
        work.set(0, 3.0)
        work.set(1, 4.0)

        assertFailsWith<IllegalArgumentException> { work.write(vector, intArrayOf(0, 0)) }

        assertContentEquals(DoubleArray(2), work.values)
        assertEquals(0, work.count)
        work.set(1, 5.0)
        work.write(vector)
        assertContentEquals(doubleArrayOf(0.0, 5.0), vector.toDoubleArray())
    }

    @Test
    fun `nonfinite solve should preserve caller vectors and recover on the next solve`() {
        val coefficient = 1e200
        val rhs = 1e200
        val matrix = SparseMatrix.ofColumns(
            2,
            2,
            listOf(listOf(0 to 1.0), listOf(0 to coefficient, 1 to 1.0)),
        )
        val solver = KotlinBasisSolver(matrix)
        assertTrue(solver.refactorize(intArrayOf(0, 1)))
        for (transpose in listOf(false, true)) {
            val vector = IndexedVector(2).also { it.store(if (transpose) 0 else 1, rhs) }
            val before = vector.toDoubleArray()

            assertFailsWith<ArithmeticException> {
                if (transpose) solver.btran(vector, 0.0) else solver.ftran(vector, 0.0)
            }

            assertContentEquals(before, vector.toDoubleArray())
            assertEquals(1, vector.count)
            vector.unit(if (transpose) 1 else 0)
            if (transpose) solver.btran(vector, 0.0) else solver.ftran(vector, 0.0)
            assertEquals(1.0, vector[if (transpose) 1 else 0])
            assertEquals(1, vector.count)
        }
        solver.close()
    }

    @Test
    fun `triangular solve should handle endpoint interior and omitted diagonals`() {
        val unitUpper = SparseMatrix.ofColumns(
            3,
            3,
            listOf(emptyList(), listOf(0 to 2.0), listOf(0 to -1.0, 1 to 3.0, 2 to 1.0)),
        )
        val unitWork = BasisWorkspace(3).apply {
            set(0, 5.0)
            set(1, 7.0)
            set(2, 2.0)
        }
        HyperSparseSolve(unitUpper, lower = false, unitDiagonal = true, densityThreshold = 1.0).solve(unitWork, 0.0)
        assertEquals(2.0, unitWork.values[2], 1e-12)
        assertEquals(1.0, unitWork.values[1], 1e-12)
        assertEquals(5.0, unitWork.values[0], 1e-12)

        val permuted = BasisTriangularMatrix(
            SparseMatrix.ofColumns(
                3,
                3,
                listOf(
                    listOf(0 to 2.0, 2 to 1.0),
                    listOf(0 to 1.0, 1 to 4.0, 2 to 3.0),
                    listOf(2 to 5.0),
                ),
            ),
        ).apply {
            moveOrderToLastInPlace(0)
            moveOrderToLastInPlace(2)
        }
        val permWork = BasisWorkspace(3).apply {
            set(0, 5.0)
            set(1, 8.0)
            set(2, 16.0)
        }
        HyperSparseSolve(permuted, lower = true, unitDiagonal = false, densityThreshold = 1.0).solve(permWork, 0.0)
        assertEquals(2.0, permWork.values[1], 1e-12)
        assertEquals(1.5, permWork.values[0], 1e-12)
        assertEquals(1.7, permWork.values[2], 1e-12)

        val missingDiag = SparseMatrix.ofColumns(2, 2, listOf(emptyList(), listOf(1 to 2.0)))
        val failWork = BasisWorkspace(2).apply { set(0, 1.0) }
        HyperSparseSolve(missingDiag, lower = true, unitDiagonal = false, densityThreshold = 1.0).solve(failWork, 0.0)
        assertFailsWith<BasisArithmeticException> { failWork.requireFinite() }
    }

    @Test
    fun `basis order should preserve links ranks and fork isolation through rank renumbering`() {
        val order = BasisOrder(size = 5, initialNextRank = Int.MAX_VALUE - 1)
        val expected = mutableListOf(0, 1, 2, 3, 4)

        val ordinaryWork = order.moveToLast(0)
        expected.remove(0)
        expected.add(0)
        assertOrderConsistent(order, expected)
        assertEquals(0L, order.moveToLast(0))

        val renumberWork = order.moveToLast(2)
        expected.remove(2)
        expected.add(2)
        assertOrderConsistent(order, expected)
        assertTrue(renumberWork > ordinaryWork)

        val fork = order.copy()
        for (pivot in listOf(1, 4, 3)) {
            assertEquals(ordinaryWork, order.moveToLast(pivot))
            expected.remove(pivot)
            expected.add(pivot)
            assertOrderConsistent(order, expected)
        }
        assertContentEquals(intArrayOf(1, 3, 4, 0, 2), fork.toIntArray())
    }

    private fun assertOrderConsistent(order: BasisOrder, expected: List<Int>) {
        assertContentEquals(expected.toIntArray(), order.toIntArray())
        val reverse = mutableListOf<Int>()
        var node = order.tail
        while (node >= 0) {
            reverse.add(node)
            node = order.prevOf(node)
        }
        assertEquals(expected.asReversed(), reverse)
        for (i in 1 until expected.size) {
            assertTrue(order.rankOf(expected[i - 1]) < order.rankOf(expected[i]))
        }
    }
}
