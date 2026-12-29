package com.eignex.klause.factor.global

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AllDifferentMatchingGrantTest {
    @Test
    fun `a translated chain should finish across grants smaller than one breadth first scan`() {
        val factor = translatedDistinct(*LongArray(16) { it.toLong() })
        val problem = Problem(0, 16, Array(16) { IntDomain(0, 15) }, arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        repeat(128) {
            if (!state.rootFixpointPending) return
            state.workLimit = state.work + 64
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        }
        assertFalse(state.rootFixpointPending)
    }

    @Test
    fun `a fixed value should be excluded before a short grant pauses matching`() {
        for (shift in listOf(0L, 1L)) {
            val factor = if (shift == 0L) AllDifferent(IntArray(16) { it })
            else translatedDistinct(*LongArray(16) { if (it == 0) shift else 0L })
            val domains = Array(16) { if (it == 0) IntDomain(7, 7) else IntDomain(0, 15) }
            val state = PropagationState(Problem(0, 16, domains, arrayOf(factor)), Assumptions.None)
            state.beginRootFixpoint().forEach { }
            state.workLimit = state.work + 64

            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

            assertFalse(7L + shift in state.intDomains.last())
        }
    }

    @Test
    fun `an exhausted alternating search should report its deficient subset across short grants`() {
        val factor = AllDifferent(IntArray(16) { it })
        val domains = Array(16) { if (it < 14) IntDomain(0, 12) else IntDomain(13, 16) }
        val state = PropagationState(Problem(0, 16, domains, arrayOf(factor)), Assumptions.None)
        state.beginRootFixpoint().forEach { }

        var conflict: IntArray? = null
        var grants = 0
        while (conflict == null && state.rootFixpointPending && grants++ < 128) {
            state.workLimit = state.work + 64
            conflict = state.advanceRootFixpoint(ExecutionControl.Never)
        }

        assertNotNull(conflict)
    }

    @Test
    fun `an interrupted matching should use the sibling Hall set after undo`() {
        val factor = translatedDistinct(*LongArray(16) { it.toLong() })
        val domains = Array(16) { i -> IntDomain(-i.toLong(), 15L - i) }
        val state = recordingState(Problem(0, 16, domains, arrayOf(factor)))
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 1) && state.tightenIntMax(1, 0))
        state.currentFactor = 0
        state.workLimit = state.work + 64
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        state.undoTo(root)
        state.currentLevel = 1
        state.currentFactor = 0
        check(state.tightenIntMin(0, 14) && state.tightenIntMin(1, 13))
        state.beginRootFixpoint().forEach { }
        var grants = 0
        while (state.rootFixpointPending && grants++ < 128) {
            state.workLimit = state.work + 64
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(-2, 11), state.intDomains[2])
    }

    @Test
    fun `a displaced match should be repaired for a later Hall deduction`() {
        val factor = translatedDistinct(*LongArray(16) { it.toLong() })
        val domains = Array(16) { i -> IntDomain(-i.toLong(), 15L - i) }
        val state = recordingState(Problem(0, 16, domains, arrayOf(factor)))
        state.currentFactor = 0
        val projection = state.factorAt(0)
        check(projection.propagate(state, 0))
        check(state.excludeIntValue(7, 0))
        state.workLimit = state.work + 64

        assertTrue(projection.propagate(state, 0))
        state.workLimit = Long.MAX_VALUE
        check(state.tightenIntMax(0, 2) && state.tightenIntMax(1, 1))
        check(state.excludeIntValue(0, 1) && state.excludeIntValue(1, 0))
        assertTrue(projection.propagate(state, 0))

        assertEquals(IntDomain(-1, 13).excludeValue(0), state.intDomains[2])
    }
}
