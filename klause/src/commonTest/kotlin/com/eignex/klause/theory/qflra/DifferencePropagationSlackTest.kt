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
import kotlin.test.assertContentEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class DifferencePropagationSlackTest {
    @Test
    fun `resuming a group of slack edges leaves the checked prefix intact`() {
        val fragment = RealDifferenceFragment(
            List(32) { RealDifferenceEdge(0, 1, BigFraction.ofLong(160L - it), guard = Lit.make(0, true)) },
            List(128) { RealDifferenceDisequality(0, 1, BigFraction.ofLong(it + 1L)) },
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
        val session = startedSession(1)
        val trail = IntArrayList()
        val values = intArrayOf(LIRA_UNASSIGNED)
        val levels = intArrayOf(1)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        var work = 0L
        val slice = ExecutionControl(Cancellation { work >= 24L }, WorkMeter { work += it })

        trail.add(0)
        values[0] = LIRA_TRUE
        assertIs<ComponentResult.Indeterminate>(graph.propagate(trail, values, levels, session, slice, null))
        work = 0L

        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, slice, null))
    }

    @Test
    fun `a slack edge becomes tight after repair and must be reconsidered after rollback`() {
        val upper = Lit.make(0, true)
        val lower = Lit.make(1, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ONE, guard = upper),
                RealDifferenceEdge(1, 0, BigFraction.MINUS_ONE, guard = lower),
            ),
            List(128) { RealDifferenceDisequality(0, 1, BigFraction.ofLong(it + 1L)) },
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 2, ExecutionControl.Never))
        val session = startedSession(2)
        val trail = IntArrayList()
        val values = IntArray(2) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1, 2)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        var work = 0L
        val slice = ExecutionControl(Cancellation { work >= 24L }, WorkMeter { work += it })

        trail.add(0)
        values[0] = LIRA_TRUE
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, slice, null))
        trail.add(1)
        values[1] = LIRA_TRUE
        assertIs<ComponentResult.Conflict>(graph.propagate(trail, values, levels, session, unlimited, null))
        graph.retract(0, 0)
        trail.clear()
        values[0] = LIRA_UNASSIGNED
        levels[1] = 1
        trail.add(1)
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        levels[0] = 2
        trail.add(0)
        values[0] = LIRA_TRUE

        val conflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, unlimited, null),
        )
        assertContentEquals(
            intArrayOf(Lit.negate(upper), Lit.negate(lower)),
            assertNotNull(conflict.explanation).literals.sortedArray(),
        )
    }

    @Test
    fun `an infinitesimal of slack preserves the checked prefix`() {
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ZERO, strict = true),
                RealDifferenceEdge(0, 1, BigFraction.ZERO, guard = Lit.make(0, true)),
            ),
            List(128) { RealDifferenceDisequality(0, 1, BigFraction.ofLong(it + 1L)) },
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
        val session = startedSession(1)
        val trail = IntArrayList()
        val values = intArrayOf(LIRA_UNASSIGNED)
        val levels = intArrayOf(1)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        var work = 0L
        val slice = ExecutionControl(Cancellation { work >= 24L }, WorkMeter { work += it })

        trail.add(0)
        values[0] = LIRA_TRUE

        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, slice, null))
    }
}
