package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class OriginalClauseSubsumptionTest {
    private fun problem(vararg clauses: Clause) = Problem(3, 0, emptyArray(), clauses.toList())

    private fun models(factors: List<Factor>, variables: Int): Set<Int> = (0 until (1 shl variables)).filter { mask ->
        factors.filterIsInstance<Clause>().all { clause ->
            clause.literals.any { Lit.evaluate(it, mask and (1 shl Lit.variable(it)) != 0) }
        }
    }.toSet()

    private class SimplifyRun(
        val problem: Problem,
        val changed: Boolean,
        val infeasible: Boolean,
        val interrupted: Boolean,
    )

    private fun simplify(
        problem: Problem,
        control: ExecutionControl = ExecutionControl.Never,
        state: ClauseSubsumptionState = ClauseSubsumptionState(),
    ): SimplifyRun {
        val matrix = PresolveMatrixCodec.load(problem, control = control, foldSingleVar = false)
            ?: return SimplifyRun(problem, changed = false, infeasible = false, interrupted = true)
        val result = OriginalClauseSubsumption.simplifyOnMatrix(matrix, matrix.newCursor(), control, state)
        if (result.infeasible || matrix.infeasible) {
            return SimplifyRun(problem, changed = result.changed, infeasible = true, interrupted = result.interrupted)
        }
        val materialized = if (result.changed) {
            assertNotNull(PresolveMatrixCodec.materialize(matrix))
        } else {
            problem
        }
        return SimplifyRun(materialized, result.changed, infeasible = false, interrupted = result.interrupted)
    }

    private fun checkModels(problem: Problem, run: SimplifyRun) {
        val expected = models(problem.factors.toList(), problem.numBoolVars)
        val reduced = if (run.infeasible) {
            emptySet()
        } else {
            assertEquals(problem.numBoolVars, run.problem.numBoolVars)
            models(run.problem.factors.toList(), run.problem.numBoolVars)
        }
        assertEquals(expected, reduced)
    }

    @Test
    fun `resolution should retain its premise and remove only the opposite target literal`() {
        val premise = clause(0, 2)
        val problem = problem(premise, clause(1, 2, 4))

        val run = simplify(problem)

        assertTrue(run.changed)
        assertEquals(2, run.problem.factors.size)
        assertSame(premise, run.problem.factors.first())
        assertEquals(setOf(2, 4), (run.problem.factors[1] as Clause).literals.toSet())
        checkModels(problem, run)
    }

    @Test
    fun `duplicate premises should keep one live clause across batched deletion`() {
        val problem = problem(clause(0, 2), clause(2, 0), clause(0, 2, 4), clause(1, 2, 4))

        val run = simplify(problem)

        assertTrue(run.changed)
        assertEquals(1, run.problem.factors.filterIsInstance<Clause>().count { it.literals.toSet() == setOf(0, 2) })
        checkModels(problem, run)
    }

    @Test
    fun `a shortened clause should revisit earlier clauses as a live premise`() {
        val problem = problem(clause(0, 2, 4), clause(1, 2), clause(0, 2))

        val run = simplify(problem)

        assertTrue(run.changed)
        assertEquals(listOf(setOf(2)), run.problem.factors.filterIsInstance<Clause>().map { it.literals.toSet() })
        checkModels(problem, run)
    }

    @Test
    fun `two polarity flips and tautological premises should not strengthen a clause`() {
        for (premise in listOf(clause(0, 2), clause(0, 1))) {
            val problem = problem(premise, clause(1, 3, 4))
            assertFalse(simplify(problem).changed)
        }
    }

    @Test
    fun `a unit conflict should refute without constructing an empty clause`() {
        val problem = problem(clause(0), clause(1))

        val run = simplify(problem)

        assertTrue(run.infeasible)
        checkModels(problem, run)
    }

    @Test
    fun `wide clauses beyond eight literals should be subsumed and self-subsumed when funded`() {
        val subsumedProblem = Problem(10, 0, emptyArray(), listOf(clause(0, 2), Clause(IntArray(10) { 2 * it })))
        val subsumedRun = simplify(subsumedProblem)
        assertTrue(subsumedRun.changed)
        assertEquals(1, subsumedRun.problem.factors.size)

        val premise = Clause(IntArray(9) { 2 * it })
        val target = Clause(intArrayOf(1) + IntArray(9) { 2 * (it + 1) })
        val strengthenProblem = Problem(10, 0, emptyArray(), listOf(premise, target))
        val strengthenRun = simplify(strengthenProblem)
        assertTrue(strengthenRun.changed)
        val reducedTarget = strengthenRun.problem.factors.filterIsInstance<Clause>().single {
            it.literals.size == 9 && 1 !in it.literals && 18 in it.literals
        }
        assertEquals((1..9).map { 2 * it }.toSet(), reducedTarget.literals.toSet())
    }

    @Test
    fun `source scheduling should preserve objective columns and mixed theory participation when counting`() {
        val channel = Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
        val realRow = realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0)
        val problem = realProblem(
            clause(0, 2),
            clause(1, 2, 4),
            channel,
            realRow,
            numBoolVars = 3,
            intDomains = arrayOf(IntDomain(0, 2)),
        )
        val context = PresolveContext(solutionSetSensitive = true, objectiveBoolCoeffs = mapOf(0 to 7L, 1 to -3L))

        val prepared = Presolver.runSource(problem, PresolveConfig.parse("off,+clause-subsume"), context)

        assertEquals(listOf(PresolvePass.SUBSUME_CLAUSES), prepared.passesFired)
        assertEquals(3, prepared.problem.numBoolVars)
        assertSame(channel, prepared.problem.factors.first { it === channel })
        assertSame(realRow, prepared.problem.factors.first { it === realRow })
        assertTrue(prepared.rebuild.isEmpty)
        assertEquals(models(problem.factors.toList(), 3), models(prepared.problem.factors.toList(), 3))
        assertTrue(prepared.problem.factors.filterIsInstance<Clause>().any { it.literals.toSet() == setOf(2, 4) })
    }

    @Test
    fun `interrupted subsumption should resume across slices instead of restarting from index zero`() {
        val filler = List(64) { clause(0, 2 * (it + 1), 2 * (it + 2)) }
        val trailing = listOf(clause(2 * 66, 2 * 67), clause(2 * 66, 2 * 67, 2 * 68))
        val problem = Problem(69, 0, emptyArray(), filler + trailing)
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = ClauseSubsumptionState()

        val firstBudget = PresolveBudget(320L)
        val first = OriginalClauseSubsumption.simplifyOnMatrix(
            matrix, cursor, firstBudget.orSpent(ExecutionControl.Never), state,
        )
        assertFalse(first.changed)
        assertTrue(first.interrupted)
        assertTrue(matrix.isLive(filler.size + 1))

        val secondBudget = PresolveBudget(Long.MAX_VALUE)
        val second = OriginalClauseSubsumption.simplifyOnMatrix(
            matrix, cursor, secondBudget.orSpent(ExecutionControl.Never), state,
        )
        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertFalse(matrix.isLive(filler.size + 1))
    }

    @Test
    fun `interrupted incremental drain should retain newly added clauses for the next slice`() {
        val initial = Problem(6, 0, emptyArray(), listOf(clause(0, 2, 4)))
        val matrix = assertNotNull(PresolveMatrixCodec.load(initial, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = ClauseSubsumptionState()

        val first = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)
        assertFalse(first.changed)
        assertFalse(first.interrupted)

        matrix.addFactor(clause(0, 6))
        matrix.addFactor(clause(0, 8))
        matrix.addFactor(clause(0, 2))

        val tightBudget = PresolveBudget(1L)
        val interrupted = OriginalClauseSubsumption.simplifyOnMatrix(
            matrix, cursor, tightBudget.orSpent(ExecutionControl.Never), state,
        )
        assertTrue(interrupted.interrupted)
        assertTrue(matrix.isLive(0))

        val resumed = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)
        assertTrue(resumed.changed)
        assertFalse(resumed.interrupted)
        assertFalse(matrix.isLive(0))
    }

    @Test
    fun `cancellation should retain only completed equivalent transformations`() {
        val problem = problem(clause(0, 2), clause(1, 2, 4), clause(2, 4), clause(0, 2, 4))
        val full = PresolveBudget(Long.MAX_VALUE)
        simplify(problem, full.orSpent(ExecutionControl.Never))
        var partial = false
        for (allowance in 0L..full.spent()) {
            val budget = PresolveBudget(allowance)

            val run = simplify(problem, budget.orSpent(ExecutionControl.Never))

            assertTrue(budget.spent() <= allowance)
            checkModels(problem, run)
            if (run.changed && budget.spent() == allowance) partial = true
        }
        assertTrue(partial)
    }

    @Test
    fun `initial subsumption should avoid scanning high-degree hub literals while staying complete`() {
        val hubCount = 120
        val clauses = ArrayList<Clause>(hubCount + 4)
        for (i in 0 until hubCount) {
            clauses.add(clause(0, 2 * (i + 1), 2 * (i + 2)))
        }
        val a = hubCount + 5
        val b = hubCount + 6
        val c = hubCount + 7
        val d = hubCount + 8
        clauses.add(clause(0, 2 * a))
        clauses.add(clause(0, 2 * a, 2 * b))
        clauses.add(clause(0, 2 * c))
        clauses.add(clause(0, 2 * c + 1, 2 * d))
        val problem = Problem(d + 1, 0, emptyArray(), clauses)
        // Scanning all peers of hub variable 0 for every clause would require > 120 * 120 * 10 = 144_000 work.
        val budget = PresolveBudget(35_000L)

        val run = simplify(problem, budget.orSpent(ExecutionControl.Never))

        assertTrue(run.changed)
        assertFalse(run.interrupted)
        assertEquals(clauses.size - 1, run.problem.factors.size)
        assertTrue(run.problem.factors.filterIsInstance<Clause>().any { it.literals.toSet() == setOf(0, 2 * d) })
    }

    @Test
    fun `incremental newly added clause should be subsumed by an existing shorter clause`() {
        val initial = Problem(3, 0, emptyArray(), listOf(clause(0, 2)))
        val matrix = assertNotNull(PresolveMatrixCodec.load(initial, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = ClauseSubsumptionState()

        val first = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)
        assertFalse(first.changed)

        val addedSlot = matrix.addFactor(clause(0, 2, 4))
        val second = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)

        assertTrue(second.changed)
        assertFalse(matrix.isLive(addedSlot))
        assertTrue(matrix.isLive(0))
    }

    @Test
    fun `resumed subsumption should invalidate cached signatures after external clause edits`() {
        val problem = Problem(4, 0, emptyArray(), listOf(clause(0, 2, 4), clause(2, 4, 6)))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = ClauseSubsumptionState()

        val first = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)
        assertFalse(first.changed)

        // Shorten slot 0 externally so it now subsumes slot 1; cached signature must refresh.
        matrix.replaceFactor(0, clause(2, 4))
        val second = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)

        assertTrue(second.changed)
        assertFalse(second.interrupted)
        assertTrue(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
    }

    @Test
    fun `short grants should resume subsumption inside a long superset clause`() {
        val width = 257
        val base = clause(0, 2)
        val superset = Clause(IntArray(width) { 2 * it })
        val problem = Problem(width, 0, emptyArray(), listOf(base, superset))

        val singleMatrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val singleGrant = PresolveBudget(81_920L)
        val singleRes = OriginalClauseSubsumption.simplifyOnMatrix(
            singleMatrix,
            singleMatrix.newCursor(),
            singleGrant.orSpent(ExecutionControl.Never),
            ClauseSubsumptionState(),
        )
        assertTrue(singleRes.changed)
        assertFalse(singleRes.interrupted)
        assertFalse(singleMatrix.isLive(1))

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = ClauseSubsumptionState()
        var finished = false
        for (grant in 0 until 128) {
            val budget = PresolveBudget(640L)
            val res = OriginalClauseSubsumption.simplifyOnMatrix(
                matrix, cursor, budget.orSpent(ExecutionControl.Never), state,
            )
            assertTrue(budget.spent() <= 640L)
            if (!res.interrupted) {
                finished = true
                break
            }
        }
        assertTrue(finished)
        assertTrue(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
    }

    @Test
    fun `external clause replacement during a paused comparison should invalidate intra-clause progress`() {
        val width = 257
        val problem = Problem(width, 0, emptyArray(), listOf(clause(0, 2), Clause(IntArray(width) { 2 * it })))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = ClauseSubsumptionState()

        val first = OriginalClauseSubsumption.simplifyOnMatrix(
            matrix, cursor, PresolveBudget(640L).orSpent(ExecutionControl.Never), state,
        )
        assertTrue(first.interrupted)
        assertTrue(matrix.isLive(1))

        // Replace slot 1 with a clause that drops literal 2 so it is no longer subsumed by [0, 2].
        val nonSuperset = Clause(IntArray(width - 1) { idx -> if (idx == 0) 0 else 2 * (idx + 1) })
        matrix.replaceFactor(1, nonSuperset)

        val resumed = OriginalClauseSubsumption.simplifyOnMatrix(matrix, cursor, ExecutionControl.Never, state)
        assertFalse(resumed.changed)
        assertFalse(resumed.interrupted)
        assertTrue(matrix.isLive(0))
        assertTrue(matrix.isLive(1))
    }

    @Test
    fun `resuming subsumption across disjoint clauses should stay bounded without suffix copies`() {
        val disjointCount = 256
        val disjoint = List(disjointCount) { i -> clause(4 * i, 4 * i + 2) }
        val disjointProblem = Problem(2 * disjointCount, 0, emptyArray(), disjoint)
        val disjointMatrix = assertNotNull(PresolveMatrixCodec.load(disjointProblem, foldSingleVar = false))
        val disjointCursor = disjointMatrix.newCursor()
        val disjointState = ClauseSubsumptionState()
        var totalDisjointSpent = 0L
        var disjointDone = false
        for (grant in 0 until 2048) {
            val budget = PresolveBudget(30L)
            val res = OriginalClauseSubsumption.simplifyOnMatrix(
                disjointMatrix, disjointCursor, budget.orSpent(ExecutionControl.Never), disjointState,
            )
            assertTrue(budget.spent() <= 30L)
            totalDisjointSpent += budget.spent()
            if (!res.interrupted) {
                disjointDone = true
                break
            }
        }
        assertTrue(disjointDone)
        assertEquals(disjointCount, disjointMatrix.liveSlotCount)
        assertTrue(totalDisjointSpent < disjointCount * 100L)
    }

    @Test
    fun `resuming subsumption across a shared posting should reuse cached peer entries`() {
        val sharedCount = 128
        val sharedClauses = ArrayList<Clause>(sharedCount + 2)
        sharedClauses.add(clause(0, 2))
        for (i in 0 until sharedCount) {
            sharedClauses.add(clause(0, 2 * (i + 2), 2 * (i + 3)))
        }
        sharedClauses.add(clause(0, 2, 2 * (sharedCount + 4)))
        val sharedProblem = Problem(sharedCount + 6, 0, emptyArray(), sharedClauses)
        val sharedMatrix = assertNotNull(PresolveMatrixCodec.load(sharedProblem, foldSingleVar = false))
        val sharedCursor = sharedMatrix.newCursor()
        val sharedState = ClauseSubsumptionState()
        var sharedDone = false
        var totalSharedSpent = 0L
        for (grant in 0 until 128) {
            val budget = PresolveBudget(640L)
            val res = OriginalClauseSubsumption.simplifyOnMatrix(
                sharedMatrix, sharedCursor, budget.orSpent(ExecutionControl.Never), sharedState,
            )
            assertTrue(budget.spent() <= 640L)
            totalSharedSpent += budget.spent()
            if (!res.interrupted) {
                sharedDone = true
                break
            }
        }
        assertTrue(sharedDone)
        assertFalse(sharedMatrix.isLive(sharedClauses.lastIndex))
        assertTrue(totalSharedSpent < 81_920L)
    }
}
