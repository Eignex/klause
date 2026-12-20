package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class OriginalClauseSubsumptionTest {
    private fun clause(vararg literals: Int) = Clause(literals)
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
        limits: OriginalClauseSubsumption.Limits = OriginalClauseSubsumption.Limits(),
    ): SimplifyRun {
        val matrix = PresolveMatrixCodec.load(problem, control = control, foldSingleVar = false)
            ?: return SimplifyRun(problem, changed = false, infeasible = false, interrupted = true)
        val result = OriginalClauseSubsumption.simplifyOnMatrix(matrix, matrix.newCursor(), control, limits)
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
    fun `clauses outside the width envelope should remain untouched`() {
        val problem = Problem(9, 0, emptyArray(), listOf(clause(0, 2), Clause(IntArray(9) { 2 * it })))

        assertFalse(simplify(problem).changed)
    }

    @Test
    fun `source scheduling should preserve objective columns and mixed theory participation when counting`() {
        val channel = Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)
        val realRow = Linear(
            intVars = intArrayOf(),
            intCoeffs = doubleArrayOf(),
            realVars = intArrayOf(0),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.GE,
            bound = 0.0,
        )
        val problem = Problem(
            3,
            1,
            arrayOf(IntDomain(0, 2)),
            listOf(clause(0, 2), clause(1, 2, 4), channel, realRow),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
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
    fun `dense unsuccessful scans should obey the candidate cap`() {
        val problem = Problem(66, 0, emptyArray(), List(64) { clause(0, 2 * (it + 1), 2 * (it + 2)) })
        val budget = PresolveBudget(Long.MAX_VALUE)

        val run = simplify(
            problem,
            budget.orSpent(ExecutionControl.Never),
            OriginalClauseSubsumption.Limits(candidates = 32),
        )

        assertFalse(run.changed)
        assertTrue(run.interrupted)
        assertTrue(budget.spent() in 1L..1000L)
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
}
