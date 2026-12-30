package com.eignex.klause.propagation.factor.arithmetic.internals

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearHelpersCompactRowTest {
    @Test
    fun `one unit leaves the last domain unread and repeated grants finish the row`() {
        val n = 32
        val row = Linear(LongArray(n) { 1 }, IntArray(n) { it }, LinearOp.LE, 10L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 10) }, row))
        val last = state.intDomains.last()
        var read = false
        state.intDomains[n - 1] = object : IntDomain by last {
            override val min: Long
                get() {
                    read = true
                    return last.min
                }
        }
        val factor = state.factorAt(0)
        state.workLimit = state.work + 1

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        assertFalse(read)
        for (attempt in 1..3 * n) {
            state.workLimit = state.work + 1
            try {
                assertTrue(factor.propagate(state, 0))
                assertTrue(read)
                assertTrue(state.intDomains.all { it.min == 0L && it.max == 10L })
                return
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        error("The row did not finish")
    }

    @Test
    fun `short grants resume tightening after each deduction`() {
        val n = 32
        val row = Linear(LongArray(n) { 1 }, IntArray(n) { it }, LinearOp.LE, 9L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 10) }, row))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 1

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        assertEquals(9L, state.intDomains.first().max)
        assertEquals(10L, state.intDomains.last().max)
        for (attempt in 1..2 * n) {
            state.workLimit = state.work + 1
            try {
                assertTrue(factor.propagate(state, 0))
                assertTrue(state.intDomains.all { it.max == 9L })
                return
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        error("The tightening pass did not finish")
    }

    @Test
    fun `undo discards the paused sum before a sibling decision`() {
        val row = Linear(longArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 10L)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, row))
        val root = state.mark()
        assertTrue(state.setInt(0, 10))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + 1
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        assertTrue(state.setInt(1, 4))
        state.currentFactor = 0
        assertTrue(factor.propagate(state, 0))

        assertEquals(6L, state.intDomains[0].max)
    }

    @Test
    fun `a cancelled queue scan resumes with the last deduction pending`() {
        val n = 129
        val row = Linear(LongArray(n) { 1 }, IntArray(n) { it }, LinearOp.LE, 9L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 10) }, row))
        state.beginRootFixpoint().forEach { }
        val stopAfter = state.work + n + 16

        assertNull(state.advanceRootFixpoint(ExecutionControl { state.work >= stopAfter }))

        assertTrue(state.rootFixpointPending)
        assertEquals(10L, state.intDomains.last().max)
        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertFalse(state.rootFixpointPending)
        assertTrue(state.intDomains.all { it.max == 9L })
    }

    @Test
    fun `an overflowing product still refutes a pinned row across short grants`() {
        val row = Linear(longArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, Long.MAX_VALUE)
        val state = recordingState(intProblem(row, IntDomain(Long.MAX_VALUE, Long.MAX_VALUE), IntDomain(0, 0)))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 2

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.workLimit = state.work + 1
        assertFalse(factor.propagate(state, 0))
    }

    @Test
    fun `a paused disequality keeps the forbidden value until every premise is ready`() {
        val n = 8
        val row = Linear(LongArray(n) { 1 }, IntArray(n) { it }, LinearOp.NE, 7L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 2) }, row), level = 1)
        for (i in 0 until n - 1) assertTrue(state.setInt(i, 1))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + 2 * n + 2

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        assertEquals(0L, state.intDomains.last().min)
        state.workLimit = state.work + n
        assertTrue(factor.propagate(state, 0))
        assertEquals(1L, state.intDomains.last().min)
        val expected = (0 until n - 1).flatMap {
            listOf(Lit.make(state.atomVarGe(it, 1), false), Lit.make(state.atomVarLe(it, 1), false))
        }
        assertContentEquals(expected.toIntArray(), state.intMinAntecedents.last())
    }

    @Test
    fun `a bound changed while paused invalidates the partial sum`() {
        val row = Linear(longArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 10L)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, row))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 1
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.workLimit = Long.MAX_VALUE
        assertTrue(state.tightenIntMin(0, 7))
        assertTrue(factor.propagate(state, 0))

        assertEquals(3L, state.intDomains.last().max)
    }

    @Test
    fun `a paused wide residual removes only the forbidden quotient`() {
        val row = Linear(longArrayOf(2, -1), intArrayOf(0, 1), LinearOp.NE, 1L)
        val fixed = IntDomain(Long.MAX_VALUE, Long.MAX_VALUE)
        val state = recordingState(intProblem(row, IntDomain(0, Long.MAX_VALUE), fixed))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 2
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.workLimit = state.work + 1
        assertTrue(factor.propagate(state, 0))

        val forbidden = 1L shl 62
        assertFalse(forbidden in state.intDomains[0])
        assertTrue(forbidden - 1 in state.intDomains[0])
        assertTrue(forbidden + 1 in state.intDomains[0])
    }
}
