package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.util.linalg.SparseMatrix
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SimplexPricingStateTest {
    @Test
    fun `steepest edge update should match exact inverse transpose row norms across pivots`() {
        val matrix = SparseMatrix.ofColumns(
            3,
            6,
            listOf(
                listOf(0 to 2.0, 1 to 1.0),
                listOf(0 to 1.0, 1 to 3.0, 2 to 2.0),
                listOf(1 to 1.0, 2 to 4.0),
                listOf(0 to 1.0),
                listOf(1 to 1.0),
                listOf(2 to 1.0),
            ),
        )
        val basis = intArrayOf(3, 4, 5)
        val pricing = SimplexPricingState(3, 6).apply { initSteepestEdge() }
        val rho = IndexedVector(3)
        val alpha = IndexedVector(3)
        val tau = IndexedVector(3)
        val probe = IndexedVector(3)

        KotlinBasisSolver(matrix).use { solver ->
            assertTrue(solver.refactorize(basis))
            for ((slot, entering) in listOf(0 to 0, 1 to 1, 2 to 2)) {
                rho.unit(slot)
                solver.btran(rho, 1.0)
                val norm = rho.nrm2()
                val trueWeight = norm * norm
                alpha.scatterColumn(matrix, entering)
                solver.ftran(alpha, 1.0)
                tau.copyFrom(rho)
                solver.ftran(tau, 1.0)

                assertFalse(pricing.updateDse(alpha, tau, slot, trueWeight, norm))
                basis[slot] = entering
                assertTrue(solver.refactorize(basis))

                for (row in 0 until 3) {
                    probe.unit(row)
                    solver.btran(probe, 1.0)
                    val expected = probe.nrm2().let { it * it }
                    assertEquals(expected, pricing.gamma[row], 1e-11)
                }
            }
        }
    }

    @Test
    fun `singleton spike update should update pivot row without tau`() {
        val pricing = SimplexPricingState(3, 6).apply { initSteepestEdge() }
        pricing.correctWeight(0, 2.0)
        pricing.correctWeight(1, 3.0)
        pricing.correctWeight(2, 4.0)
        val alpha = IndexedVector(3).apply { store(1, 2.0) }

        assertFalse(pricing.updateDse(alpha, tau = null, r = 1, trueWeight = 9.0, pivotRowNorm = 3.0))

        assertEquals(2.0, pricing.gamma[0], 1e-12)
        assertEquals(2.25, pricing.gamma[1], 1e-12)
        assertEquals(4.0, pricing.gamma[2], 1e-12)
    }

    @Test
    fun `steepest edge update should clamp cancelled or nonfinite weights above floor`() {
        val pricing = SimplexPricingState(2, 4).apply { initSteepestEdge() }
        val alpha = IndexedVector(2).apply {
            store(0, 1.0)
            store(1, 1.0)
        }
        val tau = IndexedVector(2).apply {
            store(0, 0.0)
            store(1, 100.0)
        }

        assertFalse(pricing.updateDse(alpha, tau, r = 0, trueWeight = 1.0, pivotRowNorm = 1.0))

        assertEquals(1.0, pricing.gamma[0], 1e-12)
        assertTrue(pricing.gamma[1].isFinite() && pricing.gamma[1] > 0.0)
    }

    @Test
    fun `sustained dense weight solves should switch steepest edge to Devex`() {
        val rows = 40
        val pricing = SimplexPricingState(rows, rows * 2).apply { initSteepestEdge() }
        val alpha = IndexedVector(rows).apply {
            store(0, 1.0)
            store(1, 1.0)
        }
        val denseTau = IndexedVector(rows).apply {
            for (i in 0 until 10) store(i, 1.0)
        }

        var switched = false
        for (step in 0 until 10) {
            if (pricing.updateDse(alpha, denseTau, r = 0, trueWeight = 1.0, pivotRowNorm = 1.0)) {
                switched = true
                break
            }
        }

        assertTrue(switched)
        assertFalse(pricing.steepestEdge)
        assertTrue(pricing.gamma.all { it == 1.0 })
    }

    @Test
    fun `switching from steepest edge to Devex should preserve weights above one`() {
        val rows = 40
        val pricing = SimplexPricingState(rows, rows * 2).apply { initSteepestEdge() }
        pricing.correctWeight(5, 25.0)
        pricing.correctWeight(12, 0.25)
        val alpha = IndexedVector(rows).apply {
            store(0, 1.0)
            store(1, 1.0)
        }
        val denseTau = IndexedVector(rows).apply {
            for (i in 0 until 10) store(i, 1.0)
        }

        var switched = false
        for (step in 0 until 10) {
            if (pricing.updateDse(alpha, denseTau, r = 0, trueWeight = 1.0, pivotRowNorm = 1.0)) {
                switched = true
                break
            }
        }

        assertTrue(switched)
        assertFalse(pricing.steepestEdge)
        assertEquals(25.0, pricing.gamma[5], 1e-12)
        assertEquals(1.0, pricing.gamma[12], 1e-12)
    }
}
