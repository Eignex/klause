package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BlockedClauseEliminationTest {
    private fun checkBce(numBool: Int, clauses: List<Clause>, objectiveBoolVars: Set<Int> = emptySet()): Problem =
        checkClauseElimination("bce", numBool, clauses, objectiveBoolVars)

    private fun clauseCount(problem: Problem) = problem.factors.filterIsInstance<Clause>().size

    @Test
    fun `interrupted candidate and opposite scans should retain only completed repairs`() {
        val scans = listOf(
            listOf(Clause((0..300).map(::pos).toIntArray())) to (0..300).toSet(),
            listOf(Clause((0..300).map(::pos).toIntArray()), clause(neg(0), neg(300))) to (1..300).toSet(),
            listOf(clause(pos(0), pos(1)), Clause(intArrayOf(neg(0)) + (2..300).map(::pos) + neg(1))) to
                (1..300).toSet(),
            (listOf(clause(pos(0), pos(1))) + List(300) { clause(neg(0), neg(1)) }) to (1..300).toSet(),
        )
        for ((clauses, protected) in scans) {
            for (finite in listOf(false, true)) {
                val head = if (finite) clause(pos(301), pos(302)) else clause(pos(301))
                val problem = Problem(303, 0, emptyArray(), listOf(head) + clauses)
                val matrix = assertNotNull(
                    if (finite) {
                        PresolveMatrixCodec.loadFinite(problem.bake())
                    } else {
                        PresolveMatrixCodec.load(problem)
                    },
                )
                val budget = PresolveBudget(problem.factors.size * 10L + 500L)
                val token = budget.orSpent(ExecutionControl.Never)

                val result = BlockedClauseElimination.eliminateOnMatrix(
                    matrix, matrix.newCursor(), protected, token, isFinite = finite,
                )

                assertTrue(result.changed)
                assertTrue(result.interrupted)
                assertFalse(matrix.isLive(0))
                assertEquals(problem.factors.size - 1, matrix.liveSlotCount)
                assertTrue(token())
                assertTrue(budget.spent() >= budget.allowance)
                val solved = BooleanArray(303) { it == 1 || it == 300 }
                val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
                assertTrue(clausesHold(reduced.factors, solved))
                matrix.composedRebuilds().rebuildInto(solved)
                assertTrue(clausesHold(problem.factors, solved))
            }
        }
    }

    @Test
    fun `wide clauses with a late pure literal should be eliminated cheaply via low-degree ordering`() {
        for (width in listOf(16, 257)) {
            val clauses = listOf(Clause((0..width).map(::pos).toIntArray())) +
                List(width) { clause(neg(it)) }
            val problem = Problem(width + 1, 0, emptyArray(), clauses)
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
            val budget = PresolveBudget(Long.MAX_VALUE)

            val result = BlockedClauseElimination.eliminateOnMatrix(
                matrix, matrix.newCursor(), control = budget.orSpent(ExecutionControl.Never),
            )

            assertTrue(result.changed)
            assertFalse(matrix.isLive(0))
            assertTrue(budget.spent() <= 1_000_000L + width * (width + 5L) * 20L)
            val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            val solved = BooleanArray(width + 1) { it == width }
            assertTrue(clausesHold(reduced.factors, solved))
            matrix.composedRebuilds().rebuildInto(solved)
            assertTrue(clausesHold(problem.factors, solved))
        }
    }

    @Test
    fun `interrupted blocked clause elimination should resume across slices to remove trailing blocked clauses`() {
        val clauses = List(20) { i -> clause(pos(2 * i), pos(2 * i + 1)) } +
            List(20) { i -> clause(neg(2 * i), neg(2 * i + 1)) } +
            listOf(clause(pos(40), pos(41)))
        val protected = (0 until 40).toSet()
        val problem = Problem(42, 0, emptyArray(), clauses)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val cursor = matrix.newCursor()
        val resume = ClauseSweepResume()

        val firstBudget = PresolveBudget(200L)
        val first = BlockedClauseElimination.eliminateOnMatrix(
            matrix, cursor, protected, firstBudget.orSpent(ExecutionControl.Never), resume,
        )
        assertTrue(first.interrupted)
        assertTrue(matrix.isLive(clauses.lastIndex))

        val secondBudget = PresolveBudget(Long.MAX_VALUE)
        val second = BlockedClauseElimination.eliminateOnMatrix(
            matrix, cursor, protected, secondBudget.orSpent(ExecutionControl.Never), resume,
        )
        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertFalse(matrix.isLive(clauses.lastIndex))
    }

    @Test
    fun `interrupted bce after removing an early clause should not skip the next blocked clause`() {
        val clauses = listOf(
            clause(pos(0), pos(1)),
            clause(pos(2), pos(3)),
            clause(pos(4), pos(5)),
            clause(pos(6), pos(7)),
        )
        val problem = Problem(8, 0, emptyArray(), clauses)
        val full = PresolveBudget(Long.MAX_VALUE)
        val probeMatrix = assertNotNull(PresolveMatrixCodec.load(problem))
        BlockedClauseElimination.eliminateOnMatrix(
            probeMatrix, probeMatrix.newCursor(), control = full.orSpent(ExecutionControl.Never),
        )
        var sawPartial = false
        for (step in 1..20) {
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
            val cursor = matrix.newCursor()
            val resume = ClauseSweepResume()
            val budget = PresolveBudget(full.spent() * step / 21)
            val first = BlockedClauseElimination.eliminateOnMatrix(
                matrix, cursor, control = budget.orSpent(ExecutionControl.Never), resume = resume,
            )
            if (first.changed && first.interrupted) {
                sawPartial = true
                val second = BlockedClauseElimination.eliminateOnMatrix(
                    matrix, cursor, control = ExecutionControl.Never, resume = resume,
                )
                assertFalse(second.interrupted)
                assertEquals(0, matrix.liveSlotCount)
                break
            }
        }
        assertTrue(sawPartial)
    }

    @Test
    fun `a deletion can enable the next blocked clause and both repairs run in reverse order`() {
        val problem = Problem(3, 0, emptyArray(), listOf(clause(pos(0), pos(1)), clause(neg(0), pos(2))))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))

        val result = BlockedClauseElimination.eliminateOnMatrix(matrix, matrix.newCursor(), setOf(2))

        assertFalse(result.interrupted)
        assertEquals(0, matrix.liveSlotCount)
        val assignment = booleanArrayOf(true, false, false)
        matrix.composedRebuilds().rebuildInto(assignment)
        assertTrue(clausesHold(problem.factors, assignment))
        assertFalse(assignment[2])
    }

    @Test
    fun `clauses whose only blocking variables are ineligible should be kept`() {
        val reduced = checkBce(
            2,
            listOf(clause(pos(0), pos(1)), clause(neg(0), neg(1))),
            objectiveBoolVars = setOf(0, 1),
        )
        assertEquals(2, clauseCount(reduced))
    }

    @Test
    fun `a blocked clause should be repaired on a model with an open column`() {
        val problem = openColumnProblem(
            3,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
            clause(pos(0), pos(1)),
            clause(neg(0), neg(1), pos(2)),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+bce").withEffort(maxRounds = 1))

        assertTrue(clauseCount(presolved.problem) < clauseCount(problem))
        assertRebuildsSatisfyClauses(problem, presolved)
    }

    @Test
    fun `a boolean read by an integer row should never block a clause`() {
        val problem = openColumnProblem(
            2,
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 5),
            clause(pos(0), pos(1)),
        )

        val presolved = Presolver.runSource(problem, PresolveConfig.parse("off,+bce").withEffort(maxRounds = 1))

        assertTrue(presolved.passesFired.isEmpty())
    }

    @Test
    fun `short grants should resume column eligibility and eliminate all disjoint blocked clauses`() {
        val count = 64
        val clauses = List(count) { i -> clause(pos(2 * i), pos(2 * i + 1)) }
        val problem = Problem(2 * count, 0, emptyArray(), clauses)

        val singleMatrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val singleRes = BlockedClauseElimination.eliminateOnMatrix(
            singleMatrix,
            singleMatrix.newCursor(),
            control = PresolveBudget(81_920L).orSpent(ExecutionControl.Never),
            resume = ClauseSweepResume(),
        )
        assertTrue(singleRes.changed)
        assertFalse(singleRes.interrupted)
        assertEquals(0, singleMatrix.liveSlotCount)

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val cursor = matrix.newCursor()
        val resume = ClauseSweepResume()
        var finished = false
        for (grant in 0 until 128) {
            val res = BlockedClauseElimination.eliminateOnMatrix(
                matrix,
                cursor,
                control = PresolveBudget(640L).orSpent(ExecutionControl.Never),
                resume = resume,
            )
            if (!res.interrupted) {
                finished = true
                break
            }
        }
        assertTrue(finished)
        assertEquals(0, matrix.liveSlotCount)
        val solved = BooleanArray(2 * count)
        matrix.composedRebuilds().rebuildInto(solved)
        assertTrue(clausesHold(problem.factors, solved))
    }

    @Test
    fun `external matrix edits between short grants should invalidate cached bce column eligibility`() {
        val clauses = List(8) { i -> clause(pos(2 * i), pos(2 * i + 1)) }
        val problem = openColumnProblem(
            16,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7),
            *clauses.toTypedArray(),
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val cursor = matrix.newCursor()
        val resume = ClauseSweepResume()

        val first = BlockedClauseElimination.eliminateOnMatrix(
            matrix,
            cursor,
            control = PresolveBudget(120L).orSpent(ExecutionControl.Never),
            resume = resume,
        )
        assertTrue(first.interrupted)
        assertTrue(matrix.isLive(clauses.size))

        // Externally bind both variables of the last clause to linear rows so neither can block it.
        matrix.addFactor(Linear.reified(Lit.make(14, true), intArrayOf(1), intArrayOf(0), LinearOp.LE, 3))
        matrix.addFactor(Linear.reified(Lit.make(15, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 5))

        val resumed = BlockedClauseElimination.eliminateOnMatrix(
            matrix, cursor, control = ExecutionControl.Never, resume = resume,
        )
        assertFalse(resumed.interrupted)
        assertTrue(matrix.isLive(clauses.size))
    }

    @Test
    fun `finite blocked clause elimination keeps unit clauses while source eliminates them`() {
        val problem = Problem(3, 0, emptyArray(), listOf(clause(pos(0)), clause(pos(1), pos(2))))
        val passes = listOf(PresolvePass.ELIMINATE_BLOCKED_CLAUSES)

        val finiteMatrix = assertNotNull(PresolveMatrixCodec.loadFinite(problem.bake()))
        val finiteRes = PresolvePass.ELIMINATE_BLOCKED_CLAUSES.applyMatrix(
            finiteMatrix, MatrixPassState(true, passes), PresolveContext.EMPTY, ExecutionControl.Never,
        )
        assertTrue(finiteRes.changed)
        assertTrue(finiteMatrix.isLive(0))
        assertFalse(finiteMatrix.isLive(1))
        val solved = BooleanArray(3) { it == 0 }
        finiteMatrix.composedRebuilds().rebuildInto(solved)
        assertTrue(clausesHold(problem.factors, solved))

        val sourceMatrix = assertNotNull(PresolveMatrixCodec.load(problem))
        val sourceRes = PresolvePass.ELIMINATE_BLOCKED_CLAUSES.applyMatrix(
            sourceMatrix, MatrixPassState(false, passes), PresolveContext.EMPTY, ExecutionControl.Never,
        )
        assertTrue(sourceRes.changed)
        assertFalse(sourceMatrix.isLive(0))
        assertFalse(sourceMatrix.isLive(1))
    }
}
