package com.eignex.klause.portfolio

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.ConcurrentObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.OverlapDetector
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class PortfolioObjectiveOverlapTest {
    @Test
    fun `lanes should call a caller objective one at a time`() {
        val objective = OverlapDetector(yields = 50)

        minimizeOnEveryLane(objective)

        assertFalse(objective.overlapped.get())
    }

    @Test
    fun `lanes should call a concurrent objective at the same time`() {
        val objective = object : OverlapDetector(yields = 1_000_000), ConcurrentObjective {}

        minimizeOnEveryLane(objective)

        assertTrue(objective.overlapped.get())
    }

    private fun minimizeOnEveryLane(objective: Objective) {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, emptyArray()).bake()
        val scenario = PortfolioScenario.parallel(cores = 3, kind = Kind.COP, seed = 1L)
        Portfolio.thompson(PortfolioBuilder.build(problem, scenario, objective), lanes = 3)
            .use { it.minimize(ExecutionControl.Never) }
    }
}
