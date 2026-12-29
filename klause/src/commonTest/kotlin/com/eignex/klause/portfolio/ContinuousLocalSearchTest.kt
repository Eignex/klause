package com.eignex.klause.portfolio

import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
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
    fun `the finite executor should allocate a single slot for continuous local search`() {
        val plan = source.prepareExecutionPlan(objective, preferFinite = true)

        val run = FinitePipeline.portfolioExecutor(source.bake(), scenario, objective, null, null, plan,
            ExecutionControl.Never)

        run.use { assertEquals(1, it.resources.slots.size) }
    }
}
