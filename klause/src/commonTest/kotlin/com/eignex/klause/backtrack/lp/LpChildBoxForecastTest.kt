package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class LpChildBoxForecastTest {
    @Test
    fun `only the child tightening the preferred endpoint can cross the cutoff`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(2, 6)), emptyList()))
        val children = listOf(SearchDecision.IntAtMost(0, 4L), SearchDecision.IntAtLeast(0, 5L))
        val positiveObjective = LinearObjective(intCoefficients = longArrayOf(5))
        val negativeObjective = LinearObjective(intCoefficients = longArrayOf(-5))

        val positive = children.map { forecastChildBox(session, positiveObjective, 10, 22.0, it) }
        val negative = children.map { forecastChildBox(session, negativeObjective, -30, -23.0, it) }

        assertEquals(listOf(false, true), positive)
        assertEquals(listOf(true, false), negative)
    }

    @Test
    fun `an overflowing projection supplies no bound forecast`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 4)), emptyList()))
        val objective = LinearObjective(intCoefficients = longArrayOf(Long.MAX_VALUE))

        val forecast = forecastChildBox(session, objective, 0, 1.0, SearchDecision.IntAtLeast(0, 2L))

        assertNull(forecast)
    }
}
