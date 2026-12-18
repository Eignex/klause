package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.MatrixRowSweep
import com.eignex.klause.presolve.PassOutcome
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.presolve.RowSweepOptions
import com.eignex.klause.presolve.RowSweepResult
import com.eignex.klause.presolve.observeRoundPass
import com.eignex.klause.presolve.presolveSize
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DiophantineReductionTest {
    private fun diophantineOptions(isFinite: Boolean) = RowSweepOptions(
        foldFixed = false,
        tightenActivity = false,
        strengthenCoefficients = false,
        reduceDiophantine = true,
        carveSmallDomains = isFinite,
    )

    private fun sweepSource(
        problem: Problem,
        control: ExecutionControl = ExecutionControl.Never,
    ): Pair<PresolveMatrix, RowSweepResult> {
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor(), diophantineOptions(isFinite = false), control)
        return matrix to result
    }

    private fun sweepFinite(
        problem: BakedProblem,
        control: ExecutionControl = ExecutionControl.Never,
    ): Pair<PresolveMatrix, RowSweepResult> {
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor(), diophantineOptions(isFinite = true), control)
        return matrix to result
    }

    @Test
    fun `already cancelled source and finite passes should leave the model unchanged without charging work`() {
        val source = sourceProblem(xHi = 7)
        val finite = source.bake()
        for (sourceLane in listOf(true, false)) {
            val budget = PresolveBudget(1000)
            var polls = 0
            val token = budget.orSpent(ExecutionControl {
                polls++
                true
            })

            val (_, result) = if (sourceLane) sweepSource(source, token) else sweepFinite(finite, token)

            assertFalse(result.changed)
            assertFalse(result.infeasible)
            assertTrue(result.interrupted)
            assertTrue(polls > 0)
            assertEquals(0L, budget.spent())
        }
    }

    @Test
    fun `exhaustion during residue extraction should not publish an unfinished refutation`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0, 9), IntDomain(0, 9)),
            listOf(Linear(longArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3)),
        )
        val finite = source.bake()
        for (sourceLane in listOf(true, false)) {
            val budget = PresolveBudget(1)
            val token = budget.orSpent(ExecutionControl.Never)

            val (_, result) = if (sourceLane) sweepSource(source, token) else sweepFinite(finite, token)

            assertFalse(result.changed)
            assertFalse(result.infeasible)
            assertTrue(result.interrupted)
            assertTrue(budget.spent() in 1L..30L)
        }
    }

    @Test
    fun `cancellation within a wide coefficient scan should stop residue extraction`() {
        val width = 192
        val source = Problem(
            0,
            width,
            Array(width) { IntDomain(-1, 1) },
            listOf(Linear(LongArray(width) { 2 }, IntArray(width) { it }, LinearOp.EQ, 0)),
        )
        val budget = PresolveBudget(width.toLong() + 64L)
        val token = budget.orSpent(ExecutionControl.Never)

        val (_, result) = sweepSource(source, token)

        assertTrue(result.interrupted)
        assertTrue(budget.spent() in 1L..10L * (1 + width))
        assertFalse(result.changed)
        assertFalse(result.infeasible)
    }

    @Test
    fun `cancellation during source narrowing should retain only completed bounds`() {
        val source = Problem(
            0,
            6,
            Array(6) { if (it % 3 == 0) IntDomain(0, 7) else IntDomain(0, 2) },
            listOf(
                Linear(longArrayOf(2, 3, 3), intArrayOf(0, 1, 2), LinearOp.EQ, 10),
                Linear(longArrayOf(2, 3, 3), intArrayOf(3, 4, 5), LinearOp.EQ, 10),
            ),
        )
        val oneRow = Problem(
            0,
            6,
            Array(6) { if (it % 3 == 0) IntDomain(0, 7) else IntDomain(0, 2) },
            listOf(Linear(longArrayOf(2, 3, 3), intArrayOf(0, 1, 2), LinearOp.EQ, 10)),
        )
        val firstRow = PresolveBudget(Long.MAX_VALUE)
        sweepSource(oneRow, firstRow.orSpent(ExecutionControl.Never))
        val full = PresolveBudget(Long.MAX_VALUE)
        sweepSource(source, full.orSpent(ExecutionControl.Never))
        val budget = PresolveBudget((firstRow.spent() + full.spent()) / 2L)
        val token = budget.orSpent(ExecutionControl.Never)

        val (matrix, result) = sweepSource(source, token)

        assertTrue(token())
        assertTrue(result.interrupted)
        assertEquals(2L, matrix.columns.intLower(0))
        assertEquals(5L, matrix.columns.intUpper(0))
        assertEquals(0L, matrix.columns.intLower(3))
        assertEquals(7L, matrix.columns.intUpper(3))
        assertFalse(result.infeasible)
    }

    @Test
    fun `interrupted finite scans should charge bounded chunks and retain only completed carves`() {
        val model = problem(
            arrayOf(IntDomain(0, 3), IntDomain(-1, 0), IntDomain(0, 4095), IntDomain(-2047, 0)),
            Linear(longArrayOf(1, 2), intArrayOf(0, 1), LinearOp.EQ, 0),
            Linear(longArrayOf(1, 2), intArrayOf(2, 3), LinearOp.EQ, 0),
        )
        val limit = 24L
        for (workLimited in listOf(true, false)) {
            val budget = PresolveBudget(if (workLimited) limit else Long.MAX_VALUE)
            var polls = 0
            val token = budget.orSpent(ExecutionControl {
                polls++
                !workLimited && budget.spent() >= limit
            })

            val (matrix, result) = sweepFinite(model, token)

            assertTrue(result.interrupted)
            assertTrue(polls > 0)
            assertTrue(budget.spent() in limit..(limit + 128L))
            val dom0 = assertNotNull(matrix.columns.closedIntDomainOrNull(0))
            assertTrue(0L in dom0 && 2L in dom0 && 1L !in dom0)
            val dom2 = assertNotNull(matrix.columns.closedIntDomainOrNull(2))
            assertEquals(0L, dom2.holeCount)
            assertTrue(1L in dom2)
            assertEquals(model.factors.size, matrix.liveSlotCount)
            assertFalse(result.infeasible)
        }
    }

    @Test
    fun `finite congruence reduction should charge every visited value including the final short chunk`() {
        val model = problem(
            arrayOf(IntDomain(0, 4095), IntDomain(-2047, 0)),
            Linear(longArrayOf(1, 2), intArrayOf(0, 1), LinearOp.EQ, 0),
        )
        val budget = PresolveBudget(Long.MAX_VALUE)
        var polls = 0
        val token = budget.orSpent(ExecutionControl {
            polls++
            false
        })

        val (matrix, result) = sweepFinite(model, token)

        assertTrue(result.changed)
        assertTrue(budget.spent() >= model.rootIntDomain(0).span().size - 1L)
        assertTrue(budget.spent() <= model.rootIntDomain(0).span().size + 32L)
        assertTrue(polls >= 64)
        val domain = assertNotNull(matrix.columns.closedIntDomainOrNull(0))
        for (value in 0L..4094L) assertEquals(value % 2 == 0L, value in domain)
        assertEquals(model.factors.size, matrix.liveSlotCount)
    }

    @Test
    fun `an implied equality should carve off-residue values without replacing its factor`() {
        val source = Linear(longArrayOf(2, 3, 3), intArrayOf(0, 1, 2), LinearOp.EQ, 10)
        val factor = object : Factor by source, Propagator by source.propagatorProjection() {
            override val linearForm: LinearForm = LinearForm.Relaxation(source.linearRows)
        }
        val model = problem(arrayOf(IntDomain(0, 5), IntDomain(0, 2), IntDomain(0, 2)), factor)

        val (matrix, result) = sweepFinite(model)

        assertTrue(result.changed)
        val domain = assertNotNull(matrix.columns.closedIntDomainOrNull(0))
        assertTrue(3L !in domain && 4L !in domain)
        assertTrue(2L in domain && 5L in domain)
        assertTrue(matrix.isLive(0))
    }

    @Test
    fun `a wide finite domain should tighten to its in-class endpoints`() {
        val problem = BakedProblem(
            0, 2, arrayOf(IntDomain(0, 10_000), IntDomain(0, 10_000)),
            listOf(Linear(longArrayOf(1, 2), intArrayOf(0, 1), LinearOp.EQ, 10_001)),
            alreadyFolded = true,
        )

        val (matrix, result) = sweepFinite(problem)

        assertTrue(result.changed)
        assertEquals(IntDomain(1, 9_999), matrix.columns.closedIntDomainOrNull(0))
    }

    @Test
    fun `an unfunded wide domain clip should leave the pass interrupted`() {
        val problem = BakedProblem(
            0, 2, arrayOf(IntDomain(0, 10_000), IntDomain(0, 10_000)),
            listOf(Linear(longArrayOf(1, 2), intArrayOf(0, 1), LinearOp.EQ, 10_001)),
            alreadyFolded = true,
        )
        val matrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem, foldSingleVar = false))
        val budget = PresolveBudget(8L)
        val token = budget.orSpent(ExecutionControl.Never)

        val result = budget.observeRoundPass(
            PresolvePass.REDUCE_DIOPHANTINE, PresolveLane.FINITE, token, { problem.presolveSize() }, { true },
        ) {
            val sweep = MatrixRowSweep.sweep(matrix, matrix.newCursor(), diophantineOptions(isFinite = true), token)
            when {
                sweep.infeasible -> PassOutcome.INFEASIBLE
                sweep.changed -> PassOutcome.CHANGED
                sweep.interrupted -> PassOutcome.INTERRUPTED
                else -> PassOutcome.UNCHANGED
            }
        }

        assertEquals(PassOutcome.INTERRUPTED, result)
        assertEquals(IntDomain(0, 10_000), matrix.columns.closedIntDomainOrNull(0))
    }

    private fun problem(domains: Array<IntDomain>, vararg factors: Factor) =
        Problem(numBoolVars = 0, numIntVars = domains.size, intDomains = domains, factors = factors.toList()).bake()

    private fun sourceProblem(xHi: Long, openX: Boolean = false) = Problem(
        numBoolVars = 0,
        numIntVars = 3,
        intDomains = arrayOf(IntDomain(0, xHi), IntDomain(0, 2), IntDomain(0, 2)),
        factors = listOf(Linear(longArrayOf(2, 3, 3), intArrayOf(0, 1, 2), LinearOp.EQ, 10)),
        openIntHi = booleanArrayOf(openX, false, false),
    )

    @Test
    fun `source reduction should move each closed side to the nearest in-class value`() {
        // x = 2 (mod 3), so the declared 0..7 narrows to 2..5.
        val res = Presolver.runSource(
            sourceProblem(xHi = 7),
            PresolveConfig.parse("off,+diophantine").withEffort(maxRounds = 1),
        )
        val bounds = res.problem.intBounds

        assertEquals(2L, bounds.lower(0))
        assertEquals(5L, bounds.upper(0))
    }

    @Test
    fun `source reduction should leave an open side open`() {
        val res = Presolver.runSource(
            sourceProblem(xHi = 0, openX = true),
            PresolveConfig.parse("off,+diophantine").withEffort(maxRounds = 1),
        )
        val bounds = res.problem.intBounds

        assertEquals(2L, bounds.lower(0))
        assertTrue(bounds.isOpenUpper(0))
    }

    @Test
    fun `source reduction should refute a congruence with no solution`() {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 9), IntDomain(0, 9)),
            factors = listOf(Linear(longArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3)),
        )

        val res = Presolver.runSource(p, PresolveConfig.parse("off,+diophantine").withEffort(maxRounds = 1))

        assertTrue(res.infeasible)
    }
}
