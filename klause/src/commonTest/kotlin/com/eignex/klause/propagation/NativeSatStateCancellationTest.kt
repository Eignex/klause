package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NativeSatStateCancellationTest {
    @Test
    fun `a paused blocker scan should reach the final clause and the PB row of the same pin`() {
        val clauses = List(2500) { Clause(intArrayOf(1, 2, 8 + 2 * it)) } + Clause(intArrayOf(1, 4))
        val session = PropagationSession(Problem(2504, 0, emptyArray(), clauses), nativeSat = true, pbLearning = true)
        session.addLearnedPb(longArrayOf(1, 1), intArrayOf(1, 6), 1L, 2)
        session.pinBool(1, true)
        val state = session.explanationState
        assertTrue(state.pinLit(0))
        var paused = 0

        do {
            var polls = 0
            state.runCancelled = false
            val stop = ExecutionControl { ++polls == 2 }.withBoundedPolling()
            assertNull(state.runToFixpoint(false, cancellation = stop))
            if (state.runCancelled && paused++ == 0) {
                assertNull(session.boolValue(2))
                assertNull(session.boolValue(3))
            }
        } while (state.runCancelled && paused < 8)

        assertTrue(paused > 0)
        assertFalse(state.runCancelled)
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `a pause while moving watches should resume at the swapped posting`() {
        val clauses = List(1500) { Clause(intArrayOf(1, 2, 4 + 2 * it)) }
        val session = PropagationSession(Problem(1502, 0, emptyArray(), clauses), nativeSat = true)
        val state = session.explanationState
        assertTrue(state.pinLit(0))
        var polls = 0

        assertNull(state.runToFixpoint(false, cancellation = ExecutionControl { ++polls == 2 }.withBoundedPolling()))
        assertTrue(state.runCancelled)
        state.runCancelled = false
        assertNull(state.runToFixpoint(false))
        session.pinBool(1, false)

        for (v in 2 until 1502) assertEquals(true, session.boolValue(v))
    }

    @Test
    fun `a long clause should resume its replacement scan before implying the other watch`() {
        val session = clauseSession(5000, Clause(IntArray(5000) { it * 2 }), nativeSat = true)
        val state = session.explanationState
        for (v in 2 until 5000) assertTrue(state.pinBool(v, false))
        assertNull(state.runToFixpoint(false))
        assertTrue(state.pinBool(0, false))
        var polls = 0

        assertNull(state.runToFixpoint(false, cancellation = ExecutionControl { ++polls == 2 }))
        assertTrue(state.runCancelled)
        assertNull(session.boolValue(1))
        state.runCancelled = false
        assertNull(state.runToFixpoint(false))

        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `satisfying a paused clause should start the next clause at its own first literal`() {
        val session = clauseSession(5003, Clause(IntArray(5000) { it * 2 }),
            Clause(intArrayOf(0, 10000, 10002, 10004)), nativeSat = true)
        val state = session.explanationState
        for (v in 2 until 5000) assertTrue(state.pinBool(v, false))
        assertTrue(state.pinBool(5001, false))
        assertTrue(state.pinBool(5002, false))
        assertNull(state.runToFixpoint(false))
        assertTrue(state.pinBool(0, false))
        var polls = 0
        assertNull(state.runToFixpoint(false, cancellation = ExecutionControl { ++polls == 2 }))
        assertTrue(state.runCancelled)

        state.runCancelled = false
        assertTrue(state.pinBool(1, true))
        assertNull(state.runToFixpoint(false))

        assertEquals(true, session.boolValue(5000))
    }

    @Test
    fun `undo during retired posting removal should leave all surviving implications intact`() {
        val clauses = List(1500) { Clause(intArrayOf(1, 2 + 2 * it)) }
        val session = PropagationSession(Problem(1501, 0, emptyArray(), clauses), nativeSat = true)
        val state = session.explanationState
        checkNotNull(state.nativeEngine).retireRootSource(0)
        val mark = state.mark()
        assertTrue(state.pinBool(0, true))
        var polls = 0

        assertNull(state.runToFixpoint(false, cancellation = ExecutionControl { ++polls == 2 }.withBoundedPolling()))
        assertTrue(state.runCancelled)
        assertNull(session.boolValue(2))
        state.undoTo(mark)
        state.runCancelled = false
        session.pinBool(0, true)

        assertNull(session.boolValue(1))
        for (v in 2 until 1501) assertEquals(true, session.boolValue(v))
    }
}
