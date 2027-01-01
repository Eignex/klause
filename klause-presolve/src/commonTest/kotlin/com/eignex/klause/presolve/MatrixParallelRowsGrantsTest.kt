package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class MatrixParallelRowsGrantsTest {
    @Test
    fun `short grants retain the tightest of thirty two parallel rows`() {
        val rows = List(32) { i -> Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 50 - i) }
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 50) }, rows)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()
        val budget = PresolveBudget(8192L)

        repeat(64) {
            if (matrix.liveRowCount > 1) parallel.reconcile(matrix, budget.slice(128L))
        }

        assertEquals(1, matrix.liveRowCount)
        assertEquals(19L, assertIs<MatrixRow.LongRow>(matrix.rowOrNull(31)).upper)
    }

    @Test
    fun `an edit to an indexed prefix replaces its bound before reconciliation`() {
        val rows = List(16) { i -> Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10 + i) }
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 50) }, rows)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()
        val budget = PresolveBudget(8192L)
        assertTrue(parallel.reconcile(matrix, budget.slice(128L)).interrupted)

        matrix.replaceRow(0, PresolveMatrixCodec.rowFromLinear(rows.last()))
        repeat(32) {
            if (matrix.liveRowCount > 1) parallel.reconcile(matrix, budget.slice(128L))
        }

        assertEquals(1, matrix.liveRowCount)
        assertEquals(11L, assertIs<MatrixRow.LongRow>(matrix.rowOrNull(1)).upper)
    }

    @Test
    fun `cancellation during the merge rolls back the rows and permits a retry`() {
        val rows = List(3) { i -> Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 10 + i) }
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 50) }, rows)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val parallel = MatrixParallelRows()

        val result = parallel.reconcile(matrix, ExecutionControl { matrix.liveRowCount < rows.size })

        assertTrue(result.interrupted)
        assertFalse(result.changed)
        assertEquals(rows.size, matrix.liveRowCount)
        assertEquals(rows.size, matrix.occurrences.intDegree(0))
        assertTrue(parallel.reconcile(matrix).changed)
        assertEquals(1, matrix.liveRowCount)
        assertTrue(matrix.isLive(0))
    }
}
