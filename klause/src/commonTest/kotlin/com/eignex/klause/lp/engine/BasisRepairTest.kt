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
        var factorCalls = 0
        val cancellation = ExecutionControl { if (armed) throw primary else false }
        RevisedSimplex(
            model,
            basisSolverFactory = hookedBasisSolvers(
                onRefactorize = {
                    factorCalls++
                    false
                },
                onRepair = { _, repair ->
                    armed = true
                    repair()
                },
            ),
        ).use { solver ->
            val actual = assertFailsWith<BasisArithmeticException> { solver.prepareLogicals(cancellation) }

            assertTrue(actual === primary)
            assertEquals(1, factorCalls)
        }
    }

    @Test
    fun `logical fallback should spend only the remaining repair allowance`() {
        for (limit in listOf(5L, 1000L)) {
            val delegate = KotlinBasisSolver(repairMatrix())
            var fallbacks = 0
            val solver = object : BasisSolver by delegate {
                override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair? {
                    control.charge(5)
                    return null
                }

                override fun refactorize(basicIndex: IntArray): Boolean {
                    fallbacks++
                    return delegate.refactorize(basicIndex)
                }
            }
            val control = BasisRepairControl(maxWork = limit)

            val result = recoverSlackPair(solver, control)

            assertEquals(if (limit == 5L) 0 else 1, fallbacks)
            assertEquals(limit > 5, result is BasisRecoveryResult.Recovered)
            assertEquals(5L + if (fallbacks == 0) 0 else 2 + delegate.basisOperationWork.units, control.spentWork)
            delegate.close()
        }
    }

    @Test
    fun `arithmetic callback failures should escape repair without logical fallback`() {
        for (limit in listOf(null, 1000L)) {
            val delegate = KotlinBasisSolver(repairMatrix())
            var fallbacks = 0
            var armed = false
            val failure = BasisArithmeticException("callback")
            val control = BasisRepairControl(ExecutionControl { if (armed) throw failure else false }, limit)
            val solver = object : BasisSolver by delegate {
                override fun refactorizeRepairing(basicIndex: IntArray, control: BasisRepairControl): BasisRepair? {
                    armed = true
                    return delegate.refactorizeRepairing(basicIndex, control)
                }
                override fun refactorize(basicIndex: IntArray): Boolean {
                    fallbacks++
                    return delegate.refactorize(basicIndex)
                }
            }

            val actual = assertFailsWith<BasisArithmeticException> {
                recoverSlackPair(solver, control)
            }

            assertTrue(actual === failure)
            assertEquals(0, fallbacks)
            assertTrue(delegate.singular)
            delegate.close()
        }
    }

    @Test
    fun `repair decoding should preserve permutation and map synthesized units to logical columns`() {
        val repair = BasisRepair(intArrayOf(2, -1, 0), intArrayOf(-1, 1, -1))
        val bounds = Array(6) { BasisBoundState(hasLower = true, hasUpper = false, fixed = false) }
        val statuses = arrayOf(
            VarStatus.BASIC,
            VarStatus.BASIC,
            VarStatus.BASIC,
            VarStatus.AT_LOWER,
            VarStatus.AT_LOWER,
            VarStatus.AT_LOWER,
        )

        val decoded = assertNotNull(decodeBasisRepair(repair, 3, bounds, statuses))

        assertContentEquals(intArrayOf(2, 4, 0), decoded.headings)
        assertContentEquals(intArrayOf(2, -1, 0), decoded.ownerColumns)
        assertContentEquals(intArrayOf(-1, 1, -1), decoded.ownerUnitRows)
        assertEquals(VarStatus.AT_LOWER, decoded.statuses[1])
        assertEquals(VarStatus.BASIC, decoded.statuses[4])
        val basicColumns = decoded.statuses.indices.filter { decoded.statuses[it] == VarStatus.BASIC }
        assertEquals(setOf(0, 2, 4), basicColumns.toSet())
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

        val result = repairer.recover(solver, intArrayOf(0, 1), 2, bounds, statuses, null)

        val recovered = result as BasisRecoveryResult.Recovered
        assertFalse(recovered.repaired)
        assertContentEquals(intArrayOf(2, 3), recovered.state.headings)
        assertEquals(1, repairer.metrics.logicalFallbacks)
        assertEquals(1, repairer.metrics.logicalFallbackSuccesses)
        assertEquals(1, repairer.metrics.declines[BasisRepairDecline.INVALID_REPAIR])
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

        val result = repairer.recover(solver, intArrayOf(0, 1), 2, bounds, statuses, null)

        val failed = result as BasisRecoveryResult.Failed
        assertEquals(BasisRepairDecline.LOGICAL_FALLBACK_FAILED, failed.decline)
        assertEquals(ExactBasisRankEvidence.UNAVAILABLE, failed.rankEvidence)
        assertEquals(1, repairer.metrics.logicalFallbackFailures)
        assertEquals(1, repairer.metrics.rankEvidence[ExactBasisRankEvidence.UNAVAILABLE])
        delegate.close()
    }

    @Test
    fun `exact rank evidence should separate singular and nonsingular small bases`() {
        val model = exactWorkingModel(
            listOf(
                listOf(0 to 1L, 1 to 1L),
                listOf(0 to 1L, 1 to 1L),
            ),
        )

        assertEquals(ExactBasisRankEvidence.SINGULAR, exactBasisRankEvidence(model, intArrayOf(0, 1)))
        assertEquals(ExactBasisRankEvidence.NONSINGULAR, exactBasisRankEvidence(model, intArrayOf(0, 2)))
    }

    @Test
    fun `exact rank evidence should observe arithmetic and cancellation budgets`() {
        val model = exactWorkingModel(
            listOf(
                listOf(0 to 1L, 1 to 1L),
                listOf(0 to 1L, 1 to 2L),
            ),
        )

        assertEquals(
            ExactBasisRankEvidence.RESOURCE_DECLINED,
            exactBasisRankEvidence(
                model,
                intArrayOf(0, 1),
                ExactRankLimits(maxIntermediateDigits = 1),
            ),
        )
        assertEquals(
            ExactBasisRankEvidence.CANCELLED,
            exactBasisRankEvidence(model, intArrayOf(0, 1), cancellation = ExecutionControl { true }),
        )
    }

    @Test
    fun `numerical basis repair should skip exact rank evidence on small exact-backed models`() {
        val model = exactWorkingModel(
            listOf(
                listOf(0 to 1L, 1 to 1L),
                listOf(0 to 1L, 1 to 1L),
            ),
        )
        val delegate = KotlinBasisSolver(repairMatrix())
        val repairer = EngineBasisRepairer()
        val statuses = arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.AT_LOWER)

        val result = repairer.recover(
            delegate,
            intArrayOf(0, 1),
            2,
            model.basisBoundStates(numericalMode = true),
            statuses,
            model,
            numericalMode = true,
        )

        assertEquals(ExactBasisRankEvidence.UNAVAILABLE, result.rankEvidence)
        assertTrue(result is BasisRecoveryResult.Recovered)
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

private fun recoverSlackPair(solver: BasisSolver, control: BasisRepairControl): BasisRecoveryResult =
    EngineBasisRepairer().recover(
        solver,
        intArrayOf(0, 1),
        2,
        Array(4) { BasisBoundState(true, false, false) },
        arrayOf(VarStatus.BASIC, VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.AT_LOWER),
        null,
        control = control,
    )
