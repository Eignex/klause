package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.linalg.SparseMatrix
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BasisRepairTest {
    @Test
    fun `logical preparation should preserve an arithmetic repair callback failure`() {
        val model = exactWorkingModel(listOf(listOf(0 to 1L)))
        val primary = BasisArithmeticException("preparation callback")
        var armed = false
        val cancellation = ExecutionControl { if (armed) throw primary else false }
        RevisedSimplex(
            model,
            basisSolverFactory = hookedBasisSolvers(
                onRefactorize = { false },
                onRepair = { _, repair ->
                    armed = true
                    repair()
                },
            ),
        ).use { solver ->
            val actual = assertFailsWith<BasisArithmeticException> { solver.prepareLogicals(cancellation) }

            assertTrue(actual === primary)
        }
    }

    @Test
    fun `status normalization should use current exact side presence`() {
        val headings = intArrayOf(0)
        val bounds = arrayOf(
            BasisBoundState(true, false, false),
            BasisBoundState(true, false, false),
        )
        val statuses = arrayOf(VarStatus.AT_LOWER, VarStatus.AT_UPPER)

        val normalized = assertNotNull(normalizeBasisState(headings, bounds, statuses))

        assertEquals(VarStatus.BASIC, normalized.statuses[0])
        assertEquals(VarStatus.AT_LOWER, normalized.statuses[1])
    }

    @Test
    fun `invalid repair should fall back to logicals atomically`() {
        val matrix = repairMatrix()
        val delegate = KotlinBasisSolver(matrix)
        val solver = object : BasisSolver by delegate {
            override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair =
                BasisRepair(intArrayOf(0, 0), intArrayOf(-1, -1))
        }
        val repairer = EngineBasisRepairer()
        val bounds = Array(4) { BasisBoundState(true, false, false) }
        val statuses = arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.AT_LOWER)

        val result = repairer.recover(solver, intArrayOf(0, 1), 2, bounds, statuses)

        val recovered = result as BasisRecoveryResult.Recovered
        assertFalse(recovered.repaired)
        assertContentEquals(intArrayOf(2, 3), recovered.state.headings)
        delegate.close()
    }

    @Test
    fun `failed fallback should remain a numerical decline rather than exact singularity`() {
        val delegate = KotlinBasisSolver(repairMatrix())
        val solver = object : BasisSolver by delegate {
            override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair? = null
            override fun refactorize(basicIndex: IntArray): Boolean = false
        }
        val repairer = EngineBasisRepairer()
        val bounds = Array(4) { BasisBoundState(true, false, false) }
        val statuses = arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.AT_LOWER)

        val result = repairer.recover(solver, intArrayOf(0, 1), 2, bounds, statuses)

        val failed = result as BasisRecoveryResult.Failed
        assertEquals(BasisRepairDecline.LOGICAL_FALLBACK_FAILED, failed.decline)
        delegate.close()
    }

    private fun repairMatrix(): SparseMatrix = SparseMatrix.ofColumns(
        2,
        4,
        listOf(
            listOf(0 to 1.0),
            listOf(1 to 1.0),
            listOf(0 to 1.0),
            listOf(1 to 1.0),
        ),
    )

    private fun exactWorkingModel(columns: List<List<Pair<Int, Long>>>): LpModel {
        val rows = columns.maxOfOrNull { column -> column.maxOfOrNull { it.first } ?: -1 }?.plus(1) ?: 0
        val source = exactModel(
            List(columns.size + rows) { exactColumn(0L) },
            matrix = columns.map { column ->
                column.map { (row, value) -> ExactLpEntry(row, ExactLpNumber.of(value)) }
            },
            rhs = LongArray(rows),
        )
        return assertNotNull(LpExactState(source).toWorkingModel())
    }
}
