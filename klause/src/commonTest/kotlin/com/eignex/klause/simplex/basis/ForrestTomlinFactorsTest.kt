package com.eignex.klause.simplex.basis

import com.eignex.util.linalg.SparseMatrix
import kotlin.math.abs
import kotlin.math.max
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ForrestTomlinFactorsTest {
    @Test
    fun `updates should agree with the source and fresh factors`() {
        for (shape in listOf("sparse", "spiked", "dense", "near")) {
            val source = ftSource(shape)
            val ft = KotlinBasisSolver(source, updateLimit = 100, fillFactor = 100.0)
            val basis = IntArray(source.rows) { source.rows - 1 - it }
            assertTrue(ft.refactorize(basis))
            val random = Random(193)
            for (step in 0 until 8) {
                val slot = if (step % 3 == 0) 2 else random.nextInt(source.rows)
                val entering = (basis[slot] + source.rows) % source.cols
                val spike = IndexedVector(source.rows).also { it.scatterColumn(source, entering) }
                ft.ftran(spike, 0.0)
                assertEquals(BasisUpdate.APPLIED, ft.update(slot, entering, spike, spike))
                basis[slot] = entering
                assertAgreesWithFresh(shape, source, basis, ft, step)
            }
            assertTrue(ft.refactorize(basis))
            assertAgreesWithFresh(shape, source, basis, ft, step = 0)
            ft.close()
        }
    }

    private fun assertAgreesWithFresh(
        shape: String,
        source: SparseMatrix,
        basis: IntArray,
        ft: KotlinBasisSolver,
        step: Int,
    ) {
        val fresh = KotlinBasisSolver(source)
        assertTrue(fresh.refactorize(basis))
        val rhs = DoubleArray(source.rows) { if (it == step % source.rows) 1.0 else 0.0 }
        for (transpose in listOf(false, true)) {
            for (hint in listOf(0.0, 1.0)) {
                val expected = IndexedVector(source.rows).also { it.scatter(rhs) }
                if (transpose) fresh.btran(expected, hint) else fresh.ftran(expected, hint)
                val vector = IndexedVector(source.rows).also { it.scatter(rhs) }
                if (transpose) ft.btran(vector, hint) else ft.ftran(vector, hint)
                val error = ftResidual(source, basis, rhs, vector, transpose)
                assertTrue(error <= if (shape == "near") 1e-8 else 1e-11, "$shape $step $error")
                for (i in basis.indices) {
                    assertTrue(abs(vector[i] - expected[i]) <= 1e-8 * max(1.0, abs(expected[i])))
                }
                assertEquals(vector.toDoubleArray().count { it != 0.0 }, vector.count)
            }
        }
        fresh.close()
    }

    @Test
    fun `clearing a triangular pivot row should copy no more entries than repeating the pivot`() {
        val n = 8
        val matrix = SparseMatrix.ofColumns(n, n, List(n) { j -> List(j + 1) { it to 1.0 } })
        val initial = assertIs<LuBuildResult.Built>(BasisFactors(matrix).build(IntArray(n) { it })).factors
        for (pivot in listOf(n - 1, 0, n / 2)) {
            val ft = ForrestTomlinFactors(initial)
            val spike = BasisWorkspace(n)
            spike.set(pivot, 1.0)

            assertTrue(ft.updateWithPrecomputedColumn(pivot, spike, 0.0))
            val cleared = assertNotNull(ft.lastUpdateWork)
            for (j in 0 until n) {
                for (i in 0 until n) {
                    val expected = if (i < j && (i == pivot || j == pivot)) 0.0 else matrix[i, j]
                    assertEquals(expected, ft.upper.entry(j, i))
                    assertEquals(expected, ft.transpose.entry(i, j))
                }
            }

            assertTrue(ft.updateWithPrecomputedColumn(pivot, spike, 0.0))
            assertEquals(assertNotNull(ft.lastUpdateWork).copiedEntries, cleared.copiedEntries)
        }
    }

    @Test
    fun `a fork should solve with a private column after repeated interior removals`() {
        val n = 8
        val last = n - 1
        val matrix = SparseMatrix.ofColumns(n, n, List(n) { listOf(it to 1.0) })
        val initial = assertIs<LuBuildResult.Built>(BasisFactors(matrix).build(IntArray(n) { it })).factors
        val ft = ForrestTomlinFactors(initial)
        val spike = BasisWorkspace(n)
        for (i in 0 until n) spike.set(i, i + 1.0)
        assertTrue(ft.updateWithPrecomputedColumn(last, spike, 0.0))
        spike.clear()
        spike.set(4, 1.0)
        assertTrue(ft.updateWithPrecomputedColumn(4, spike, 0.0))
        val fork = assertNotNull(ft.fork { false })
        spike.clear()
        assertFalse(fork.updateWithPrecomputedColumn(last, spike, 0.0))
        for (pivot in listOf(2, 6, 1, 5)) {
            spike.clear()
            spike.set(pivot, 1.0)
            assertTrue(fork.updateWithPrecomputedColumn(pivot, spike, 0.0))
        }

        for (owner in listOf(ft, fork)) {
            val rhs = BasisWorkspace(n)
            rhs.set(last, n.toDouble())
            HyperSparseSolve(owner.upper, lower = false, unitDiagonal = false, densityThreshold = 1.0).solve(rhs, 0.0)
            assertEquals(1.0, rhs.values[last])
            for (i in 0 until last) {
                val retained = if (owner === ft) i != 4 else i == 0 || i == 3
                val coefficient = if (retained) i + 1.0 else 0.0
                assertEquals(coefficient, owner.transpose.entry(i, last))
                assertEquals(if (retained) -coefficient else 0.0, rhs.values[i])
            }
        }
    }

    @Test
    fun `changing a triangular column should copy at most one extra entry per row`() {
        val n = 8
        val pivot = n - 1
        val matrix = SparseMatrix.ofColumns(n, n, List(n) { j -> List(j + 1) { it to 1.0 } })
        val initial = assertIs<LuBuildResult.Built>(BasisFactors(matrix).build(IntArray(n) { it })).factors
        for (insert in listOf(false, true)) {
            val ft = ForrestTomlinFactors(initial)
            val spike = BasisWorkspace(n)
            if (insert) {
                spike.set(pivot, 1.0)
                assertTrue(ft.updateWithPrecomputedColumn(pivot, spike, 0.0))
            }
            for (i in 0 until n) spike.set(i, 2.0)

            assertTrue(ft.updateWithPrecomputedColumn(pivot, spike, 0.0))
            val changed = assertNotNull(ft.lastUpdateWork)
            for (i in 0 until n) {
                assertEquals(2.0, ft.upper.entry(pivot, i))
                assertEquals(2.0, ft.transpose.entry(i, pivot))
            }
            assertTrue(ft.updateWithPrecomputedColumn(pivot, spike, 0.0))
            assertTrue(changed.copiedEntries <= 2 * assertNotNull(ft.lastUpdateWork).copiedEntries)
        }
    }

    @Test
    fun `a fork should change one interior coefficient without recopying its growing row`() {
        val n = 8
        val matrix = SparseMatrix.ofColumns(n, n, List(n) { listOf(it to 1.0) })
        val initial = assertIs<LuBuildResult.Built>(BasisFactors(matrix).build(IntArray(n) { it })).factors
        val ft = ForrestTomlinFactors(initial)
        val spike = BasisWorkspace(n)
        for (j in listOf(1, 3, 5, 7, 2, 6, 4)) {
            spike.clear()
            spike.set(0, j.toDouble())
            spike.set(j, 1.0)
            assertTrue(ft.updateWithPrecomputedColumn(j, spike, 0.0))
        }
        val fork = assertNotNull(ft.fork { false })
        spike.clear()
        spike.set(0, -2.0)
        assertFalse(fork.updateWithPrecomputedColumn(3, spike, 0.0))
        assertEquals(3.0, fork.transpose.entry(0, 3))
        spike.set(3, 1.0)

        assertTrue(fork.updateWithPrecomputedColumn(3, spike, 0.0))
        val changed = assertNotNull(fork.lastUpdateWork)
        assertTrue(fork.updateWithPrecomputedColumn(3, spike, 0.0))
        assertTrue(changed.copiedEntries <= 2 * assertNotNull(fork.lastUpdateWork).copiedEntries)
        for (owner in listOf(ft, fork)) {
            val solver = HyperSparseSolve(owner.transpose, lower = true, unitDiagonal = false, densityThreshold = 1.0)
            val rhs = BasisWorkspace(n)
            rhs.set(0, 1.0)
            solver.solve(rhs, 0.0)
            for (j in 1 until n) {
                val expected = if (owner === fork && j == 3) -2.0 else j.toDouble()
                assertEquals(expected, owner.upper.entry(j, 0))
                assertEquals(-expected, rhs.values[j])
            }
        }
    }

    @Test
    fun `sparse pivot should clear fewer slices than a rejected dense spike`() {
        val n = 32
        val matrix = SparseMatrix.ofColumns(n, n, List(n) { listOf(it to 1.0) })
        val initial = assertIs<LuBuildResult.Built>(BasisFactors(matrix).build(IntArray(n) { it })).factors
        val ft = ForrestTomlinFactors(initial)
        val spike = BasisWorkspace(n)
        for (i in 1 until n) spike.set(i, 1.0)
        assertFalse(ft.updateWithPrecomputedColumn(0, spike, 0.0))
        val dense = assertNotNull(ft.lastUpdateWork)

        spike.clear()
        spike.set(1, 2.0)
        assertTrue(ft.updateWithPrecomputedColumn(1, spike, 0.0))
        val sparse = assertNotNull(ft.lastUpdateWork)

        val denseCleanup = dense.units - dense.columnProducts - dense.rowProducts - dense.copiedEntries
        val sparseCleanup = sparse.units - sparse.columnProducts - sparse.rowProducts - sparse.copiedEntries
        assertTrue(sparseCleanup in 1L until denseCleanup)
        for (i in 0 until n) assertEquals(ft.upper.entry(0, i), ft.transpose.entry(i, 0))
    }

    @Test
    fun `fill advice should request a rebuild before the update count limit`() {
        val source = SparseMatrix.ofColumns(
            3,
            4,
            listOf(listOf(0 to 1.0), listOf(1 to 1.0), listOf(2 to 1.0), List(3) { it to 1.0 }),
        )
        val solver = KotlinBasisSolver(source, updateLimit = 100, fillFactor = 1.0)
        assertTrue(solver.refactorize(intArrayOf(0, 1, 2)))
        val spike = IndexedVector(3).also { it.scatterColumn(source, 3) }
        solver.ftran(spike)

        assertEquals(BasisUpdate.REFACTORIZE, solver.update(0, 3, spike))

        assertEquals(1, solver.updateCount)
        assertTrue(solver.nnz > 3)
        val report = assertNotNull(solver.lastUpdateWork)
        assertEquals(solver.nnz, report.upperEntries + report.transformEntries)
        for (transpose in listOf(false, true)) {
            val rhs = doubleArrayOf(2.0, 3.0, 4.0)
            spike.scatter(rhs)
            if (transpose) solver.btran(spike) else solver.ftran(spike)
            assertEquals(0.0, ftResidual(source, intArrayOf(3, 1, 2), rhs, spike, transpose))
        }
    }

    @Test
    fun `checked update arithmetic should decline atomically and recover scratch`() {
        // Each spike has a representable pivot and ratios; U times spike fails in scratch.
        for ((diagonal, incoming) in listOf(1e200 to 1e200, 1e-200 to 1e-200)) {
            val matrix = SparseMatrix.ofColumns(2, 2, listOf(listOf(0 to diagonal), listOf(1 to 1.0)))
            val initial = assertIs<LuBuildResult.Built>(
                BasisFactors(matrix).build(intArrayOf(0, 1), LuPivotPolicy(absoluteTolerance = 0.0)),
            ).factors
            val ft = ForrestTomlinFactors(initial)
            val before = List(2) { j -> List(2) { i -> ft.upper.entry(j, i) } }
            val beforeTranspose = List(2) { j -> List(2) { i -> ft.transpose.entry(j, i) } }
            val beforeOrder = ft.upper.orderArray().copyOf()
            val spike = BasisWorkspace(2)
            spike.set(initial.symbolic.columnPosition[0], incoming)

            assertFalse(ft.update(initial.symbolic.columnPosition[0], spike, 0.0))

            assertEquals(before, List(2) { j -> List(2) { i -> ft.upper.entry(j, i) } })
            assertEquals(beforeTranspose, List(2) { j -> List(2) { i -> ft.transpose.entry(j, i) } })
            assertContentEquals(beforeOrder, ft.upper.orderArray())
            assertEquals(0, ft.updateCount)
            spike.clear()
            spike.set(initial.symbolic.columnPosition[0], 1.0)
            assertTrue(ft.update(initial.symbolic.columnPosition[0], spike, 0.0))
            assertEquals(1, ft.updateCount)
        }
    }

    @Test
    fun `displaced row arithmetic should decline without publishing adjacency or transforms`() {
        val matrix = SparseMatrix.ofColumns(
            2,
            2,
            listOf(listOf(0 to 1.0), listOf(0 to 1e200, 1 to 1e-200)),
        )
        val initial = assertIs<LuBuildResult.Built>(
            BasisFactors(matrix).build(intArrayOf(0, 1), LuPivotPolicy(absoluteTolerance = 0.0)),
        ).factors
        val ft = ForrestTomlinFactors(initial)
        val before = List(2) { j -> List(2) { i -> ft.upper.entry(j, i) } }
        val rows = List(2) { j -> List(2) { i -> ft.transpose.entry(j, i) } }
        val spike = BasisWorkspace(2)
        spike.set(0, 1.0)
        spike.set(1, 1.0)

        assertFalse(ft.update(initial.symbolic.columnPosition[0], spike, 0.0))

        assertEquals(before, List(2) { j -> List(2) { i -> ft.upper.entry(j, i) } })
        assertEquals(rows, List(2) { j -> List(2) { i -> ft.transpose.entry(j, i) } })
        assertEquals(0, ft.updateCount)
        assertEquals(0, ft.transformEntries)
        assertTrue(assertNotNull(ft.lastUpdateWork).units > 0)
    }

    @Test
    fun `fork keeps diagonal and order positions isolated across subsequent updates`() {
        val source = ftSource("spiked", n = 12)
        val initial = assertIs<LuBuildResult.Built>(
            BasisFactors(source).build(IntArray(12) { it }),
        ).factors
        val original = ForrestTomlinFactors(initial)
        val forked = assertNotNull(original.fork { false })

        val spike = BasisWorkspace(12)
        spike.set(0, 1.0)
        spike.set(5, 0.5)
        spike.set(11, -0.25)
        assertTrue(original.update(0, spike, 1e-10))

        assertEquals(1, original.updateCount)
        assertEquals(0, forked.updateCount)
        assertContentEquals(IntArray(12) { it }, forked.upper.orderArray())
        assertEquals(initial.upper[0, 0], forked.diagonal[0])

        spike.clear()
        spike.set(3, 1.0)
        spike.set(7, 0.25)
        assertTrue(forked.update(3, spike, 1e-10))
        assertEquals(1, forked.updateCount)
        assertEquals(3, forked.upper.orderArray().last())
        assertEquals(0, original.upper.orderArray().last())
    }

    @Test
    fun `sparse leading pivots should meter order updates with dimension-independent work`() {
        fun sweepIdentity(n: Int): Pair<ForrestTomlinWork, ForrestTomlinWork> {
            val matrix = SparseMatrix.ofColumns(n, n, List(n) { listOf(it to 1.0) })
            val initial = assertIs<LuBuildResult.Built>(BasisFactors(matrix).build(IntArray(n) { it })).factors
            val ft = ForrestTomlinFactors(initial)
            val spike = BasisWorkspace(n)

            spike.set(n - 1, 1.0)
            assertTrue(ft.updateWithPrecomputedColumn(n - 1, spike, 0.0))
            val trailing = assertNotNull(ft.lastUpdateWork)
            assertEquals(0L, trailing.orderUpdates)

            var firstLeading: ForrestTomlinWork? = null
            for (pivot in 0 until n) {
                spike.clear()
                spike.set(pivot, 1.0)
                assertTrue(ft.updateWithPrecomputedColumn(pivot, spike, 0.0))
                val report = assertNotNull(ft.lastUpdateWork)
                if (firstLeading == null) firstLeading = report
                assertEquals(firstLeading.orderUpdates, report.orderUpdates)
                assertTrue(report.orderUpdates > 0L)
                assertTrue(report.units > trailing.units)
            }
            assertContentEquals(IntArray(n) { it }, ft.upper.orderArray())
            val rhs = BasisWorkspace(n).apply { set(0, 3.0) }
            HyperSparseSolve(ft.upper, lower = false, unitDiagonal = false, densityThreshold = 0.0).solve(rhs, 1.0)
            assertEquals(3.0, rhs.values[0])
            return trailing to assertNotNull(firstLeading)
        }

        val (_, smallLeading) = sweepIdentity(16)
        val (_, largeLeading) = sweepIdentity(256)
        assertEquals(smallLeading.orderUpdates, largeLeading.orderUpdates)
        assertEquals(smallLeading.units, largeLeading.units)
    }
}

internal fun ftSource(shape: String, n: Int = 8): SparseMatrix {
    val random = Random(23)
    val rows = (0 until n).shuffled(random)
    val slots = (0 until n).shuffled(random)
    return SparseMatrix.ofColumns(
        n,
        2 * n,
        List(2 * n) { column ->
            List(n) { row ->
                val i = rows[row]
                val j = slots[column % n]
                val base = when {
                    i == j -> if (shape == "near" && i == n - 1) 1e-7 else (n + 2).toDouble()
                    shape == "near" && i < j -> 1.0
                    shape == "sparse" && (i == (j + 1) % n || j == (i + 1) % n) -> -1.0
                    shape == "spiked" && (i == 2 || j == 5) -> 1.0
                    shape == "dense" -> ((i * 3 + j * 5) % 7 - 3).toDouble()
                    else -> 0.0
                }
                val extra = when {
                    column < n -> 0.0
                    shape == "near" -> 0.125 * base
                    i == j -> 0.5
                    i == (j + 3) % n -> 0.125
                    else -> 0.0
                }
                row to (base + extra)
            }
        },
    )
}

// A negative entry of `basis` stands for the unit column of the row that `unitRows` names in its place.
internal fun ftResidual(
    source: SparseMatrix,
    basis: IntArray,
    rhs: DoubleArray,
    solution: IndexedVector,
    transpose: Boolean,
    unitRows: IntArray = IntArray(basis.size) { -1 },
): Double {
    fun entry(row: Int, slot: Int): Double = when {
        basis[slot] >= 0 -> source[row, basis[slot]]
        row == unitRows[slot] -> 1.0
        else -> 0.0
    }
    var error = 0.0
    var scale = 1.0
    for (i in basis.indices) {
        var product = 0.0
        for (j in basis.indices) {
            product += (if (transpose) entry(j, i) else entry(i, j)) * solution[j]
        }
        error = max(error, abs(product - rhs[i]))
        scale = max(scale, max(abs(product), abs(rhs[i])))
    }
    return error / scale
}
