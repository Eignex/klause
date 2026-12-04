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
import kotlin.test.assertNotNull

class LpChildBoxAttributionTest {
    @Test
    fun `one propagated objective term can close the gap left by the direct split`() {
        val session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 8) }, listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        )))
        val objective = LinearObjective(intCoefficients = longArrayOf(2, 5))
        val first = SearchDecision.IntAtLeast(0, 4)
        val attribution = assertNotNull(LpChildBoxAttribution.capture(session, objective, 0, 20.0, first))

        session.pinIntAtLeast(0, 4)

        assertEquals(LpChildBoxAttribution.Cause.SINGLE_OTHER_TERM, attribution.classify(session))
    }

    @Test
    fun `a bound requiring two propagated objective terms has a combined cause`() {
        val session = PropagationSession(Problem(0, 3, Array(3) { IntDomain(0, 8) }, listOf(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, -1), intArrayOf(0, 2), LinearOp.LE, 0),
        )))
        val objective = LinearObjective(intCoefficients = longArrayOf(0, 2, 3))
        val first = SearchDecision.IntAtLeast(0, 4)
        val attribution = assertNotNull(LpChildBoxAttribution.capture(session, objective, 0, 20.0, first))

        session.pinIntAtLeast(0, 4)

        assertEquals(LpChildBoxAttribution.Cause.COMBINED_TERMS, attribution.classify(session))
    }
}
