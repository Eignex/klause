package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class TablePropagatorGroupTest {
    @Test
    fun `tables sharing a relation should each tighten a contiguous column to its supported endpoint`() {
        for (endpoint in listOf(0L, 1L)) {
            val relation = longArrayOf(endpoint, 0, endpoint, 1)
            val problem = intProblem(
                Array(4) { IntDomain(0, 1) },
                Table(intArrayOf(0, 1), relation),
                Table(intArrayOf(2, 3), relation),
            )
            val state = PropagationState(problem, Assumptions.None)

            assertNull(state.runToFixpoint(allFactors = true))

            val supported = IntDomain(endpoint, endpoint)
            assertEquals(supported, state.intDomains[0])
            assertEquals(supported, state.intDomains[2])
        }
    }
}
