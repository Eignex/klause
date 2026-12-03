package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealArrayMinMax
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds

class OpenPortfolioTest {
    @Test
    fun `real min max portfolio should retain an incumbent without quarantining workers`() {
        val source = Problem(0, 0, emptyArray(), arrayOf(RealArrayMinMax(2, intArrayOf(0, 1), true)),
            numRealVars = 3, realLower = doubleArrayOf(0.0, 1.0, 0.0), realUpper = doubleArrayOf(2.0, 3.0, 3.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, 1.0))
        val request = OpenTheoryRequest(source, objective)

        val result = optimum(OpenTheoryPipeline.execute(request,
            TheoryParams(maxInstructions = 1000, randomSeed = 17), FiniteEngine.MIXED))

        val point = when (result) {
            is OpenTheoryOptimum.Optimal -> result.assignment
            is OpenTheoryOptimum.Bounded -> requireNotNull(result.incumbent)
            else -> error("expected a checked min max incumbent")
        }
        assertEquals("1", point.realValue(2))
        assertTrue(result.stats.portfolio.arms.isNotEmpty())
        assertTrue(result.stats.portfolio.arms.all { it.failure == null })
    }

    private fun openColumns(n: Int, vararg factors: Factor): Problem {
        val open = Bits(n).also { bits -> for (v in 0 until n) bits.set(v) }
        return Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(LongArray(n), LongArray(n), open, open),
            factors = arrayOf(*factors),
        )
    }

    private fun params() = TheoryParams(cancellation = ExecutionControl.after(10.seconds))

    private fun satisfied(execution: OpenTheoryExecution) = assertIs<OpenTheoryExecution.Satisfy>(execution).result

    private fun optimum(execution: OpenTheoryExecution) = assertIs<OpenTheoryExecution.Optimize>(execution).result

    @Test
    fun `completion should keep source identity beside a bound narrowed execution model`() {
        val original = openColumns(1, Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 7))
        val working = Problem(
            numBoolVars = 0,
            factors = original.factors,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(0),
                longArrayOf(0),
                Bits(1),
                Bits(1).also { it.set(0) },
            ),
        )
        val plan = working.prepareExecutionPlan(original, objective = null, maximize = false, preferFinite = false)
        val request = OpenTheoryRequest(
            working,
            componentPlan = requireNotNull(plan.componentPlan),
            preparedPlan = plan,
        )

        val result = satisfied(OpenTheoryPipeline.executePortfolio(request, params(), cores = 4))

        assertEquals("7", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(0))
    }

    @Test
    fun `open construction should materialize private replicas for lanes beyond its recipe count`() {
        val model = openColumns(1, Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 7))
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())

        val result = satisfied(OpenTheoryPipeline.executePortfolio(request, params(), cores = 8))

        val witness = assertIs<OpenTheoryResult.Sat>(result)
        assertEquals("7", witness.assignment.intValue(0))
        assertEquals(8, witness.stats.portfolio.arms.size)
    }

    @Test
    fun `open optimization should skip neighborhood owner construction without an accepted point`() {
        val model = openColumns(1,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
        )
        val request = OpenTheoryRequest(model, LinearObjective(intCoefficients = longArrayOf(1)))
        val result = optimum(OpenTheoryPipeline.executePortfolio(request, params()))

        val proof = assertIs<OpenTheoryOptimum.Infeasible>(result)
        val arms = proof.stats.portfolio.arms
        assertTrue(arms.any { it.label == "theory/exact-rational-descent" && it.lifecycle.firstQueryNanos != null })
        val companions = arms.filter { "/exact-neighborhood" in it.label }
        assertEquals(3, companions.size)
        companions.forEach { assertNull(it.lifecycle.firstQueryNanos) }
        val stages = proof.stats.smt.completeSearchStages.orEmpty()
        assertTrue(stages.keys.none { it.startsWith("openNeighborhoodOwnerConstructionNanos.") })
    }

    @Test
    fun `local search should find a witness of an open model no theory decides`() {
        val model = openColumns(
            3,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 3),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 4),
            Product(0, 1, 2),
        )

        val result = satisfied(OpenTheoryPipeline.searchWithoutTheory(model, params()))

        assertEquals("12", assertIs<OpenTheoryResult.Sat>(result).assignment.intValue(2))
    }

    @Test
    fun `the theory arm should refute an unsatisfiable open model on one lane or several`() {
        // 2·x0 = 1 has no integer solution, which local search can never show.
        val model = openColumns(1, Linear(intArrayOf(2), intArrayOf(0), LinearOp.EQ, 1))
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())
        for (cores in listOf(1, 4)) {
            val result = satisfied(OpenTheoryPipeline.executePortfolio(request, params(), cores))

            assertIs<OpenTheoryResult.Unsat>(result, "cores=$cores")
        }
    }

    @Test
    fun `real only models should materialize exact neighborhood workers beside the theory`() {
        val model = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 3.0),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())

        val result = assertIs<OpenTheoryResult.Sat>(satisfied(OpenTheoryPipeline.executePortfolio(request, params())))

        assertTrue(result.stats.portfolio.arms.any { it.label.startsWith("ls/exact-neighborhood") })
    }

    @Test
    fun `the portfolio should prove the optimum of an open model on one lane or several`() {
        // Minimize x0 + x1 with x0 ≥ 7 and x1 ≥ x0 − 2 over open columns: 7 + 5.
        val model = openColumns(
            2,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 7),
            Linear(intArrayOf(1, -1), intArrayOf(1, 0), LinearOp.GE, -2),
        )
        val request = OpenTheoryRequest(model, LinearObjective(intCoefficients = longArrayOf(1, 1)))
        for (cores in listOf(1, 4)) {
            val result = optimum(OpenTheoryPipeline.executePortfolio(request, params(), cores))

            assertEquals(BigFraction.ofLong(12), assertIs<OpenTheoryOptimum.Optimal>(result, "cores=$cores").value)
        }
    }

    @Test
    fun `the portfolio should return all exact coordinates of a mixed satisfying witness`() {
        val wide = parseBigInt("9223372036854775808")
        val integerModel = openColumns(1, Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, wide))
        val model = Problem(
            numBoolVars = 0,
            intBounds = integerModel.intBounds,
            factors = integerModel.factors + Linear(
                intArrayOf(),
                doubleArrayOf(),
                intArrayOf(0),
                doubleArrayOf(3.0),
                LinearOp.EQ,
                1.0,
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(model, componentPlan = model.componentPlan())

        val result = satisfied(OpenTheoryPipeline.executePortfolio(request, params()))

        val sat = assertIs<OpenTheoryResult.Sat>(result)
        assertEquals(wide.toString(), sat.assignment.intValue(0))
        assertEquals("1/3", sat.assignment.realValue(0))
        assertTrue(sat.stats.portfolio.arms.isNotEmpty())
    }

    @Test
    fun `local search should bound the optimum of an open model no theory decides`() {
        val model = openColumns(
            3,
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 3),
            Linear(intArrayOf(1), intArrayOf(1), LinearOp.EQ, 4),
            Product(0, 1, 2),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 1))
        val params = TheoryParams(nodeBudget = NodeBudget(2_000))

        val result = optimum(OpenTheoryPipeline.searchWithoutTheory(model, params, objective))

        assertEquals(BigFraction.ofLong(12), assertIs<OpenTheoryOptimum.Bounded>(result).value)
    }
}
