package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ElementPropagatorAliasTest {
    @Test
    fun `aliases should share one search through sparse result gaps`() {
        val count = 64
        val even = intDomainFromSurvivors(LongArray(count) { 2L * it })
        val cell = intDomainFromSurvivors(LongArray(count + 1) { if (it == 0) 0L else 2L * it - 1 })
        val problem = intProblem(
            Element(0, 1, LongArray(count) { 2L }, true, 0),
            IntDomain(0, count - 1L), even, cell,
        )
        val state = PropagationState(problem, Assumptions.None)
        var seeks = 0
        state.intDomains[2] = object : IntDomain by cell {
            override fun higher(value: Long): Long {
                seeks++
                return cell.higher(value)
            }
        }

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(0, 0), state.intDomains[1])
        assertTrue(seeks <= count)
    }
}
