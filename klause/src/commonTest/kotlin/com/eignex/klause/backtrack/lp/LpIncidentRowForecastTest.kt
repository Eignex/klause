package com.eignex.klause.backtrack.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.Test
import kotlin.test.assertEquals

class LpIncidentRowForecastTest {
    @Test
    fun `the ordinary first child can reach the cutoff from two independent incident rows`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 8) }, listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(0, 2), LinearOp.LE, 0),
        )))
        val objective = LinearObjective(intCoefficients = longArrayOf(2, 1, 1))
        val first = SearchDecision.IntAtLeast(0, 4)
        val second = SearchDecision.IntAtMost(0, 3)

        val forecast = LpIncidentRowForecast(session, objective).order(first, second, 15.0)

        assertEquals(true to false, forecast)
    }

    @Test
    fun `a bound that needs a row outside the incident set is unavailable`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 8) }, listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.LE, 0),
        )))
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 0, 1))
        val first = SearchDecision.IntAtLeast(0, 4)
        val second = SearchDecision.IntAtMost(0, 3)

        val forecast = LpIncidentRowForecast(session, objective).order(first, second, 4.0)

        assertEquals(false to false, forecast)
    }
}
