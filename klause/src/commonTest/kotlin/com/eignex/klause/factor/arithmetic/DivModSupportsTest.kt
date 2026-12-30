package com.eignex.klause.factor.arithmetic

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DivModSupportsTest {
    @Test
    fun `one visit grant pauses fresh division tuple construction and repeated grants find the conflict`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 4095L),
            IntDomain(2048L, 2048L),
            IntDomain(0L, 1L),
        )
        val state = PropagationState(problem, Assumptions.None)
        val factor = state.factorAt(0)
        state.workLimit = state.work + 1L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertTrue(state.work <= state.workLimit)

        var outcome: Boolean? = null
        for (attempt in 1..64) {
            state.workLimit = state.work + 256L
            try {
                outcome = factor.propagate(state, 0)
                break
            } catch (_: FinitePropagationInterrupted) {
                assertTrue(state.work <= state.workLimit)
            }
        }
        assertEquals(false, outcome)
    }

    @Test
    fun `one visit grant pauses a cached division support scan and resumes to prune`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 127L),
            IntDomain(0L, 63L),
            IntDomain(0L, 1L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        assertTrue(factor.propagate(state, 0))

        assertTrue(state.setInt(2, 1L))
        state.workLimit = state.work + 1L
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertTrue(state.work <= state.workLimit)
        assertTrue(0L in state.intDomains[0])

        var finished = false
        for (attempt in 1..64) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                assertTrue(state.work <= state.workLimit)
            }
        }
        assertTrue(finished)
        assertEquals(64L, state.intDomains[0].valueCount)
        assertTrue((0L..127L).all { (it in state.intDomains[0]) == (it % 2L == 1L) })
    }

    @Test
    fun `short grants pause and resume variable divisor construction and pruning`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(0L, 63L),
            IntDomain(1L, 8L),
            IntDomain(8L, 8L),
            IntDomain(0L, 0L),
        )
        val direct = PropagationState(problem, Assumptions.None)
        assertNull(direct.runToFixpoint(allFactors = true))

        val sliced = PropagationState(problem, Assumptions.None)
        val factor = sliced.factorAt(0)
        var pauses = 0
        var finished = false
        for (attempt in 1..128) {
            sliced.workLimit = sliced.work + 16L
            try {
                assertTrue(factor.propagate(sliced, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                assertTrue(sliced.work <= sliced.workLimit)
                pauses++
            }
        }
        assertTrue(finished)
        assertTrue(pauses > 1)
        for (variable in direct.intDomains.indices) {
            assertEquals(direct.intDomains[variable], sliced.intDomains[variable])
        }
    }

    @Test
    fun `short grants pause and resume transient uncached division supports without retaining them`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 127L),
            IntDomain(0L, 63L),
            IntDomain(1L, 1L),
        )
        val state = recordingState(problem)
        state.divModSupportCells = DIV_MOD_MAX_CACHED_CELLS
        val cellsBefore = state.divModSupportCells
        val factor = state.factorAt(0)
        var pauses = 0
        var finished = false

        for (attempt in 1..128) {
            state.workLimit = state.work + 16L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                assertTrue(state.work <= state.workLimit)
                pauses++
            }
        }
        assertTrue(finished)
        assertTrue(pauses > 1)
        assertEquals(cellsBefore, state.divModSupportCells)
        assertEquals(64L, state.intDomains[0].valueCount)
        assertTrue((0L..127L).all { (it in state.intDomains[0]) == (it % 2L == 1L) })
    }

    @Test
    fun `cancellation pauses division support filtering and resumes to exact pruning`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 511L),
            IntDomain(0L, 255L),
            IntDomain(1L, 1L),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        var slices = 0
        while (state.rootFixpointPending && slices < 32) {
            var polls = 0
            assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
            slices++
        }

        assertFalse(state.rootFixpointPending)
        assertTrue(slices > 1)
        assertEquals(256L, state.intDomains[0].valueCount)
        assertTrue((0L..511L).all { (it in state.intDomains[0]) == (it % 2L == 1L) })
    }

    @Test
    fun `undo while paused discards partial division support scan before a sibling branch`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 63L),
            IntDomain(0L, 31L),
            IntDomain(0L, 1L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        assertTrue(factor.propagate(state, 0))
        val root = state.mark()
        state.currentLevel = 1
        assertTrue(state.setInt(2, 0L))
        state.workLimit = state.work + 16L
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        state.currentLevel = 1
        assertTrue(state.setInt(2, 1L))
        assertTrue(factor.propagate(state, 0))

        assertEquals(32L, state.intDomains[0].valueCount)
        assertTrue((0L..63L).all { (it in state.intDomains[0]) == (it % 2L == 1L) })
    }
}
