package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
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
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DifferencePropagationActivationTest {
    @Test
    fun `guard setup stops before traversing the whole literal range`() {
        val variables = 4096
        val fragment = RealDifferenceFragment(emptyList())
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 128L }, WorkMeter { work += it })

        assertNull(DifferencePropagation.prepare(fragment, variables, stop))

        assertTrue(work < variables)
    }

    @Test
    fun `unguarded activation can finish across slices smaller than the group`() {
        val fragment = RealDifferenceFragment(
            emptyList(),
            List(256) { RealDifferenceDisequality(0, 0, BigFraction.ZERO) },
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 0, ExecutionControl.Never))
        val session = startedSession(0)
        val trail = IntArrayList()
        val values = IntArray(0)
        val levels = IntArray(0)
        var work = 0L
        val slice = ExecutionControl(Cancellation { work >= 160L }, WorkMeter { work += it })

        assertIs<ComponentResult.Indeterminate>(graph.propagate(trail, values, levels, session, slice, null))
        work = 0L

        assertIs<ComponentResult.Conflict>(graph.propagate(trail, values, levels, session, slice, null))
    }

    @Test
    fun `retracting a partial group drops its disequalities and resets the cursor for the opposite guard`() {
        val fragment = RealDifferenceFragment(
            emptyList(),
            List(256) { RealDifferenceDisequality(0, 0, BigFraction.ZERO, Lit.make(0, true)) } +
                RealDifferenceDisequality(1, 1, BigFraction.ZERO, Lit.make(0, false)),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
        val session = startedSession(1)
        val trail = IntArrayList().also { it.add(0) }
        val values = intArrayOf(LIRA_TRUE)
        val levels = intArrayOf(1)
        var work = 0L
        val stop = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })

        assertIs<ComponentResult.Indeterminate>(graph.propagate(trail, values, levels, session, stop, null))

        graph.retract(0, 0)
        values[0] = 0
        val conflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
        )
        assertContentEquals(intArrayOf(Lit.make(0, true)), assertNotNull(conflict.explanation).literals)
    }
}
