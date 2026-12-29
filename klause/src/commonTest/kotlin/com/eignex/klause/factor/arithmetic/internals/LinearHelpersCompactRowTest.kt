package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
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
        repeat(3 * n) {
            state.workLimit = state.work + 1
            try {
                assertTrue(factor.propagate(state, 0))
                assertTrue(read)
                assertTrue(state.intDomains.all { it.min == 0L && it.max == 10L })
                return
            } catch (_: FinitePropagationInterrupted) {
                return@repeat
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
        repeat(2 * n) {
            state.workLimit = state.work + 1
            try {
                assertTrue(factor.propagate(state, 0))
                assertTrue(state.intDomains.all { it.max == 9L })
                return
            } catch (_: FinitePropagationInterrupted) {
                return@repeat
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
}
