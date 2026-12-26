package com.eignex.klause.portfolio

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class PortfolioBuilderCoreDeferralTest(
    private val cores: Int,
    private val arms: Int,
) {
    @Test
    fun `mixed optimization pool should defer core worker while keeping all cores supplied`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(longArrayOf(1, 2))
        val scenario = PortfolioScenario.sequential(Kind.COP).copy(cores = cores, arms = arms)

        val workers = PortfolioBuilder.build(problem, scenario, objective)

        workers.useAll {
            val core = workers.single { it.label == "bt/core-guided" }
            assertTrue(core.improvementOnly)
            assertTrue(core.auxiliaryProof)
            assertTrue(workers.count { !it.improvementOnly } >= cores)
            assertTrue(workers.any { it.family == ArmFamily.Backtrack && !it.improvementOnly })
            assertTrue(workers.any { it.family == ArmFamily.LocalSearch && !it.improvementOnly })
        }
    }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "cores={0} arms={1}")
        fun parameters(): List<Array<Any>> = listOf(
            arrayOf(1, PortfolioScenario.DEFAULT_ARMS),
            arrayOf(4, PortfolioScenario.DEFAULT_ARMS),
            arrayOf(8, 10),
        )
    }
}
