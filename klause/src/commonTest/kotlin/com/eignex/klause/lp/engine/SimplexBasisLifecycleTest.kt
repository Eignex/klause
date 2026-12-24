package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisUpdate
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.util.linalg.SparseMatrix
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SimplexBasisLifecycleTest {
    @Test
    fun `default basis solver should honor a configured refactorUpdateLimit above fifty`() {
        val matrix = SparseMatrix.ofColumns(1, 2, listOf(listOf(0 to 1.0), listOf(0 to 1.0)))
        val lifecycle = SimplexBasisLifecycle(1, 2)
        val solver = lifecycle.solver(
            matrix = matrix,
            factory = null,
            updateLimit = 64,
            entryLimit = Long.MAX_VALUE,
            workLimit = Long.MAX_VALUE,
        ) { false }
        try {
            assertTrue(solver.refactorize(intArrayOf(0)))
            val spike = IndexedVector(1)
            for (step in 1..63) {
                spike.unit(0)
                assertEquals(BasisUpdate.APPLIED, solver.update(0, step and 1, spike))
            }
            spike.unit(0)
            assertEquals(BasisUpdate.REFACTORIZE, solver.update(0, 0, spike))
        } finally {
            lifecycle.retire()
        }
    }
}
