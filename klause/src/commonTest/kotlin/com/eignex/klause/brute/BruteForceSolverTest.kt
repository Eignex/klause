package com.eignex.klause.brute

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.objective.WideScore
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BruteForceSolverTest {
    @Test
    fun `solve should report unknown when the assignment budget prevents search`() {
        val solver = BruteForceSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())
        val params = listOf(BruteForceParams(maxSteps = 0), BruteForceParams(maxInstructions = 0))

        for (param in params) {
            val result = solver.solve(param)

            assertEquals(TerminationReason.BudgetExhausted, assertIs<SolveResult.Unknown>(result).reason)
        }
    }

    @Test
    fun `minimize should prove optimality when the budget covers the whole assignment space`() {
        val solver = BruteForceSolver(Problem(0, 0, emptyArray(), emptyArray()).bake())

        val result = solver.minimize(LinearObjective(), BruteForceParams(maxSteps = 1))

        assertIs<MinimizeResult.Optimal>(result)
    }

    @Test
    fun `admission should use survivor cardinalities across signed word spans`() {
        val domain = intDomainFromSurvivors(longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE))
        val problem = Problem(0, 2, arrayOf(domain, domain), emptyArray()).bake()

        assertTrue(BruteForceSolver.fits(problem, cap = 9))
        assertFalse(BruteForceSolver.fits(problem, cap = 8))
    }

    @Test
    fun `enumeration should visit every sparse signed word assignment once`() {
        val values = longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE)
        val domain = intDomainFromSurvivors(values)
        val problem = Problem(0, 2, arrayOf(domain, domain), emptyArray()).bake()

        val actual = BruteForceSolver(problem).enumerate(BruteForceParams(randomSeed = 0L))
            .map { it.ints.toList() }.toList()

        val expected = values.flatMap { x -> values.map { y -> listOf(x, y) } }.toSet()
        assertEquals(9, actual.size)
        assertEquals(expected, actual.toSet())
    }

    @Test
    fun `minimize should prove the strict optimum of linear values that tie in binary64`() {
        val solver = BruteForceSolver(Problem(0, 2, arrayOf(IntDomain(1, 1), IntDomain(0, 7)), emptyArray()).bake())
        val objective = LinearObjective(intCoefficients = longArrayOf(1L shl 60, 1L))

        val result = solver.minimize(objective, BruteForceParams(randomSeed = 0L))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(listOf(1L, 0L), optimal.sample.ints.toList())
    }

    @Test
    fun `minimize should prove the optimum of a caller scored product`() {
        val solver = BruteForceSolver(Problem(0, 2, arrayOf(grid, grid), emptyArray()).bake())

        val result = solver.minimize(Objective(::productScore), BruteForceParams())

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(listOf(2L, 3L), optimal.sample.ints.toList())
        assertEquals(2.0, optimal.objective)
    }

    @Test
    fun `minimize should prove the exact optimum among scores that tie in binary64`() {
        val solver = BruteForceSolver(Problem(0, 2, arrayOf(grid, grid), emptyArray()).bake())
        val objective = WideScore { productScore(it).toLong() }

        val result = solver.minimize(objective, BruteForceParams())

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(listOf(2L, 3L), optimal.sample.ints.toList())
        assertEquals(objective.exact(2L), optimal.exactObjective)
    }

    @Test
    fun `minimize should return the best admitted point when the optimum is rejected`() {
        val solver = BruteForceSolver(Problem(0, 2, arrayOf(grid, grid), emptyArray()).bake())
        val objective = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun admits(sample: Sample): Boolean = sample.ints.toList() != listOf(2L, 3L)
        }

        val result = solver.minimize(objective, BruteForceParams())

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(listOf(3L, 2L), optimal.sample.ints.toList())
        assertEquals(3.0, optimal.objective)
    }

    @Test
    fun `minimize should not refute a model whose feasible points are all rejected`() {
        val solver = BruteForceSolver(Problem(0, 2, arrayOf(grid, grid), emptyArray()).bake())
        val objective = object : SelectiveObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun admits(sample: Sample): Boolean = false
        }

        val result = solver.minimize(objective, BruteForceParams())

        assertEquals(TerminationReason.SolutionsRejected, assertIs<MinimizeResult.Unknown>(result).reason)
    }
}

private val grid = intDomainFromSurvivors(longArrayOf(0, 1, 2, 3))

// Minimized at (2, 3) with score 2; the runner-up is (3, 2) with score 3.
private fun productScore(sample: Sample): Double {
    val x = sample.intValue(0)
    val y = sample.intValue(1)
    return ((x * y - 6) * (x * y - 6) + x).toDouble()
}
