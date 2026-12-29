package com.eignex.klause.portfolio

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.portfolioExecutor
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class ContinuousLocalSearchTest {
    private val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
    private val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
    private val scenario = PortfolioScenario.parallel(4, Kind.COP, EngineMix.LOCAL_SEARCH)

    @Test
    fun `the builder should leave spare cores idle for a single continuous walk`() {
        val workers = PortfolioBuilder.build(source.bake(), scenario, objective)

        workers.useAll {
            assertEquals(listOf(ArmFamily.LocalSearch), workers.map { it.family })
        }
    }

    @Test
    fun `a caller score should keep independent continuous walks`() {
        val score = Objective { it.reals.single() }

        val workers = PortfolioBuilder.build(source.bake(), scenario, score)

        workers.useAll { assertEquals(scenario.arms, workers.size) }
    }

    @Test
    fun `real choices should keep independent continuous walks`() {
        val problem = realProblem(Abs.real(0, 1),
            realLower = doubleArrayOf(-1.0, 0.0), realUpper = doubleArrayOf(1.0, 1.0))

        val workers = PortfolioBuilder.build(problem.bake(), scenario, objective)

        workers.useAll { assertEquals(scenario.arms, workers.size) }
    }

    @Test
    fun `the finite executor should allocate a single slot for continuous local search`() {
        val plan = source.prepareExecutionPlan(objective, preferFinite = true)

        val run = FinitePipeline.portfolioExecutor(source.bake(), scenario, objective, null, null, plan,
            ExecutionControl.Never)

        run.use { assertEquals(1, it.resources.slots.size) }
    }
}
