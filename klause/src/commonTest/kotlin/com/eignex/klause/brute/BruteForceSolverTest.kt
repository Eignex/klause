package com.eignex.klause.brute

import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveSupport
import com.eignex.klause.solver.objective.ScopedObjective
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.objective.WideScore
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.util.numbers.BigFraction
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

    @Test
    fun `minimize should complete the reals a linear objective weighs`() {
        val solver = BruteForceSolver(mixed())

        val result = solver.minimize(discreteMinusReal, BruteForceParams())

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(-10.0, optimal.objective)
        assertEquals(0L, optimal.sample.intValue(0))
        assertEquals(10.0, optimal.sample.approximateRealValue(0))
    }

    @Test
    fun `solve should find a point whose reals differ from their starting values`() {
        val solver = BruteForceSolver(mixed(sumRow(LinearOp.EQ, 12.5)))

        val result = solver.solve(BruteForceParams())

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(12.5, sample.intValue(0) + sample.approximateRealValue(0))
    }

    @Test
    fun `solve should refute a model whose real rows no assignment satisfies`() {
        val solver = BruteForceSolver(mixed(sumRow(LinearOp.GE, 13.5)))

        assertIs<SolveResult.Unsat>(solver.solve(BruteForceParams()))
    }

    @Test
    fun `minimize should enforce fractional rows over integers beside a real`() {
        val rows = listOf(fractionalRow(0.75, strict = false), fractionalRow(0.5, strict = true))

        for (row in rows) {
            val solver = BruteForceSolver(mixed(row, RealFiniteDomain(0, doubleArrayOf(3.0, 7.0))))

            val result = solver.minimize(LinearObjective(intCoefficients = longArrayOf(1L)), BruteForceParams())

            assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
        }
    }

    @Test
    fun `minimize should refute a model whose reals admit no completion under a caller score`() {
        val solver = BruteForceSolver(mixed(sumRow(LinearOp.GE, 13.5)))

        val result = solver.minimize(Objective { -it.approximateRealValue(0) }, BruteForceParams())

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `minimize should report a real ray along which the objective descends`() {
        val solver = BruteForceSolver(mixed(upper = Double.POSITIVE_INFINITY))

        val result = solver.minimize(discreteMinusReal, BruteForceParams())

        assertTrue(assertIs<MinimizeResult.Unbounded>(result).direction.single() > BigFraction.ZERO)
    }

    @Test
    fun `minimize should not prove an optimum that a strict real row only approaches`() {
        val strict = Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 4.0, true)
        val solver = BruteForceSolver(mixed(strict))

        val result = solver.minimize(discreteMinusReal, BruteForceParams())

        assertTrue(assertIs<MinimizeResult.BestFound>(result).sample.approximateRealValue(0) < 4.0)
    }

    @Test
    fun `minimize should choose among the finite values of a real`() {
        val solver = BruteForceSolver(mixed(RealFiniteDomain(0, doubleArrayOf(3.0, 7.0))))

        val result = solver.minimize(discreteMinusReal, BruteForceParams())

        assertEquals(-7.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `solve should settle a finite real membership`() {
        val solver = BruteForceSolver(mixed(RealFiniteDomain(0, doubleArrayOf(3.0, 7.0)), sumRow(LinearOp.EQ, 9.0)))

        val result = solver.solve(BruteForceParams())

        assertEquals(2L, assertIs<SolveResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `minimize should prove a tolerance optimum over reals`() {
        val row = Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 4.0)
        val problem = tolerantReals(arrayOf(row), doubleArrayOf(0.0), doubleArrayOf(10.0))
        val solver = BruteForceSolver(problem.bake())

        val result = solver.minimize(LinearObjective(realCoefficients = doubleArrayOf(-1.0)), BruteForceParams())

        assertEquals(-4.0, assertIs<MinimizeResult.Optimal>(result).objective, absoluteTolerance = 0.01)
    }

    @Test
    fun `minimize should not prove a caller score that may read a real`() {
        val solver = BruteForceSolver(mixed())

        val result = solver.minimize(Objective { -it.approximateRealValue(0) }, BruteForceParams())

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `minimize should prove a caller score whose support holds no real`() {
        val solver = BruteForceSolver(mixed(sumRow(LinearOp.GE, 11.5)))
        val objective = object : ScopedObjective {
            override val support: ObjectiveSupport = ObjectiveSupport(ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = sample.intValue(0).toDouble()
        }

        val result = solver.minimize(objective, BruteForceParams())

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `minimize should not prove an optimum past a refused real completion`() {
        val solver = BruteForceSolver(mixed())
        val objective = object : ScopedObjective, SelectiveObjective {
            override val support: ObjectiveSupport = ObjectiveSupport(ints = intArrayOf(0))
            override fun evaluate(sample: Sample): Double = sample.intValue(0).toDouble()
            override fun admits(sample: Sample): Boolean = sample.intValue(0) > 0L
        }

        val result = solver.minimize(objective, BruteForceParams())

        assertEquals(1.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }
}

// An integer in 0..3 beside a real in [0, upper].
private fun mixed(vararg factors: Factor, upper: Double = 10.0) = Problem(
    numBoolVars = 0, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 3)), factors = arrayOf(*factors),
    numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(upper),
).bake()

private val discreteMinusReal =
    LinearObjective(intCoefficients = longArrayOf(1L), realCoefficients = doubleArrayOf(-1.0))

// Half the integer, at least or above bound.
private fun fractionalRow(bound: Double, strict: Boolean) =
    Linear(intArrayOf(0), doubleArrayOf(0.5), intArrayOf(), doubleArrayOf(), LinearOp.GE, bound, strict)

// The integer plus the real, against bound.
private fun sumRow(op: LinearOp, bound: Double) =
    Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), op, bound)

private val grid = intDomainFromSurvivors(longArrayOf(0, 1, 2, 3))

// Minimized at (2, 3) with score 2; the runner-up is (3, 2) with score 3.
private fun productScore(sample: Sample): Double {
    val x = sample.intValue(0)
    val y = sample.intValue(1)
    return ((x * y - 6) * (x * y - 6) + x).toDouble()
}
