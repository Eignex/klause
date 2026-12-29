package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class DifferencePropagationPrefixTest {
    @Test
    fun `adding one disequality costs the same after a longer checked prefix`() {
        val count = 16
        val fragment = RealDifferenceFragment(
            emptyList(),
            List(count) { RealDifferenceDisequality(0, 1, BigFraction.ONE, Lit.make(it, true)) },
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, count, ExecutionControl.Never))
        val session = startedSession(count)
        val trail = IntArrayList()
        val values = IntArray(count) { LIRA_UNASSIGNED }
        val levels = IntArray(count) { it + 1 }
        var work = 0L
        val control = ExecutionControl(accounting = WorkMeter { work += it })
        val costs = LongArray(count)

        for (variable in values.indices) {
            trail.add(variable)
            values[variable] = LIRA_TRUE
            work = 0L
            assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, control, null))
            costs[variable] = work
        }

        assertEquals(costs[1], costs.last())
    }

    @Test
    fun `a stop after activating equality leaves the checked disequality due for recheck`() {
        val count = 128
        val guard = Lit.make(0, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ZERO, guard = guard),
                RealDifferenceEdge(1, 0, BigFraction.ZERO, guard = guard),
            ),
            listOf(RealDifferenceDisequality(0, 1, BigFraction.ZERO)),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, count, ExecutionControl.Never))
        val session = startedSession(count)
        val trail = IntArrayList()
        val values = IntArray(count) { LIRA_UNASSIGNED }
        val levels = IntArray(count) { 1 }
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        for (variable in values.indices) {
            trail.add(variable)
            values[variable] = LIRA_TRUE
        }
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })

        assertIs<ComponentResult.Indeterminate>(graph.propagate(trail, values, levels, session, stop, null))

        assertIs<ComponentResult.Conflict>(graph.propagate(trail, values, levels, session, unlimited, null))
    }
}
