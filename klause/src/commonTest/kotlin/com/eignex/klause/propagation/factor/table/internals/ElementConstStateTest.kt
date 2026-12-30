package com.eignex.klause.propagation.factor.table.internals

import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ElementConstStateTest {
    @Test
    fun `a shared index and result without a fixed point should conflict on every wake`() {
        val problem = intProblem(Element(0, 0, longArrayOf(1, 2, 3), false, 0), IntDomain(0, 2))
        val state = PropagationState(problem, Assumptions.None)
        val factor = state.factorAt(0)

        val first = factor.propagate(state, 0)
        val second = factor.propagate(state, 0)

        assertFalse(first)
        assertFalse(second)
    }

    @Test
    fun `a shared index and result should retain only fixed points at the given offset`() {
        val problem = intProblem(Element(0, 0, longArrayOf(-2, 0, -1, 1), false, -2), IntDomain(-2, 1))
        val state = PropagationState(problem, Assumptions.None)

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(intDomainFromSurvivors(longArrayOf(-2, 1)), state.intDomains[0])
    }
}
