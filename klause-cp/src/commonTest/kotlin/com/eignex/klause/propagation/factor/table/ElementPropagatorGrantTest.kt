package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Element
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ElementPropagatorGrantTest {
    @Test
    fun `a paused element scan should keep its supports across a second scan`() {
        val cells = LongArray(256) { if (it < 2) it + 2L else 4L }
        val problem = Problem(
            0, 7,
            arrayOf(
                IntDomain(0, 255), IntDomain(0, 3), IntDomain(0, 0), IntDomain(1, 1),
                IntDomain(3, 3), IntDomain(0, 0), IntDomain(0, 0),
            ),
            arrayOf(Element(0, 1, cells, true, 0), Element(5, 6, longArrayOf(2L), true, 0)),
        )
        val state = recordingState(problem)
        state.currentFactor = 0
        state.workLimit = state.work + 64
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        state.workLimit = Long.MAX_VALUE
        state.currentFactor = 1
        check(state.factorAt(1).propagate(state, 1))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(0, 3).excludeValue(2), state.intDomains[1])
    }

    @Test
    fun `short grants finish the live position scan and narrow the result`() {
        val count = 256
        val problem = intProblem(
            Element(0, 1, LongArray(count) { it + 2L }, true, 0),
            IntDomain(0, count - 1L), IntDomain(0, 9), *Array(count) { IntDomain(2, 7) },
        )
        val state = recordingState(problem)
        state.beginRootFixpoint().forEach { }

        repeat(256) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(2, 7), state.intDomains[1])
    }

    @Test
    fun `short grants discard disjoint positions and remove unsupported result values`() {
        val count = 256
        val problem = intProblem(
            Element(0, 1, LongArray(count) { it + 2L }, true, 1),
            IntDomain(1, count.toLong()), IntDomain(0, 255),
            *Array(count) { if (it % 2 == 0) IntDomain(it.toLong(), it.toLong()) else IntDomain(-2, -1) },
        )
        val state = recordingState(problem)
        state.beginRootFixpoint().forEach { }

        repeat(256) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        for (i in 0L..255L) {
            assertEquals(i % 2 == 0L, (i + 1) in state.intDomains[0])
            assertEquals(i % 2 == 0L, i in state.intDomains[1])
        }
    }

    @Test
    fun `a changed input invalidates support already visited before the pause`() {
        for (changed in 0..2) {
            val problem = intProblem(
                Element(0, 1, LongArray(256) { if (it == 0) 2L else 3L }, true, 0),
                IntDomain(0, 255), IntDomain(0, 9), IntDomain(0, 2), IntDomain(5, 7),
            )
            val state = recordingState(problem)
            val factor = state.factorAt(0)
            state.workLimit = state.work + 64
            assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
            check(state.tightenIntMin(changed, if (changed == 1) 4 else 1))

            state.beginRootFixpoint().forEach { }
            repeat(32) {
                if (state.rootFixpointPending) {
                    state.workLimit = state.work + 64
                    assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
                }
            }
            assertFalse(state.rootFixpointPending)

            assertEquals(if (changed == 2) 1L else 5L, state.intDomains[1].min)
            assertEquals(if (changed == 2) 0L else 1L, state.intDomains[0].min)
        }
    }

    @Test
    fun `undo after cancellation restores support in the sibling branch`() {
        val problem = intProblem(
            Element(0, 1, LongArray(256) { if (it == 0) 2L else 3L }, true, 0),
            IntDomain(0, 255), IntDomain(0, 9), IntDomain(0, 4), IntDomain(5, 7),
        )
        val state = recordingState(problem)
        val root = state.mark()
        check(state.tightenIntMin(2, 3))
        state.beginRootFixpoint().forEach { }
        var polls = 0
        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
        assertTrue(state.rootFixpointPending)

        state.undoTo(root)
        check(state.tightenIntMax(2, 1))
        repeat(32) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(0L, state.intDomains[1].min)
        assertTrue(1L in state.intDomains[1])
        assertFalse(3L in state.intDomains[1])
    }

    @Test
    fun `short grants find a late common value in two sparse domains`() {
        val evens = IntDomain(0, 258).excludeValues(LongArray(129) { it * 2L + 1 })!!
        val odds = IntDomain(1, 257).excludeValues(LongArray(127) { it * 2L + 2 })!!
        val problem = intProblem(Element(0, 1, longArrayOf(2), true, 0), IntDomain(0, 0), odds, evens)
        val state = recordingState(problem)
        state.beginRootFixpoint().forEach { }

        repeat(128) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(256, 256), state.intDomains[1])
        assertEquals(IntDomain(256, 256), state.intDomains[2])
    }
}
