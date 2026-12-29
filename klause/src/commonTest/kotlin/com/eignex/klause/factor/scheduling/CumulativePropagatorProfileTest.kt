package com.eignex.klause.factor.scheduling

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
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

class CumulativePropagatorProfileTest {
    @Test
    fun `short grants should finish a feasible root with distinct completions`() {
        val n = 32
        val factor = Cumulative(IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 1 }, 32)
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 100L + it) }, factor))
        state.beginRootFixpoint().forEach { }

        repeat(128) {
            state.workLimit = state.work + 8
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            if (!state.rootFixpointPending) return
        }
        error("The feasible root never reached a fixpoint")
    }

    @Test
    fun `a shave should cross more compulsory parts than fit in a grant`() {
        val n = 16
        val factor = Cumulative(IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 2 }, 3)
        val state = recordingState(intProblem(Array(n) {
            if (it == n - 1) IntDomain(0, 20) else IntDomain(it.toLong(), it.toLong())
        }, factor))
        state.beginRootFixpoint().forEach { }

        repeat(256) {
            state.workLimit = state.work + 5
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            if (!state.rootFixpointPending) {
                assertEquals(15L, state.intDomains[n - 1].min)
                return
            }
        }
        error("The blocked starts never cleared the profile")
    }

    @Test
    fun `a wake for an absent start should cost less than the first sweep`() {
        val n = 16
        val factor = Cumulative(
            IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 1 }, 3,
            presents = IntArray(n) { Lit.make(0, it != 0) },
        )
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 100L + it) }, factor, numBoolVars = 1))
        check(state.pinBool(0, true))
        val before = state.work
        check(state.factorAt(0).propagate(state, 0))
        val sweep = state.work - before
        check(state.tightenIntMax(0, 50))

        val wake = state.work
        assertTrue(state.factorAt(0).propagate(state, 0))

        assertTrue(state.work - wake < sweep)
    }

    @Test
    fun `a smaller common window that still holds all energy should spare the edge sweeps`() {
        val factor = Cumulative(intArrayOf(0, 1, 2), LongArray(3) { 2 }, longArrayOf(2, 2, 3), 3)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, factor))
        val before = state.work
        check(state.factorAt(0).propagate(state, 0))
        val sweep = state.work - before
        check(state.tightenIntMax(1, 9))

        val wake = state.work
        assertTrue(state.factorAt(0).propagate(state, 0))

        assertTrue(state.work - wake < sweep)
    }

    @Test
    fun `losing common slack should resume forward edge finding without compulsory parts`() {
        val factor = Cumulative(intArrayOf(0, 1, 2), LongArray(3) { 2 }, longArrayOf(2, 2, 3), 3)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, factor))
        check(state.factorAt(0).propagate(state, 0))
        check(state.tightenIntMax(0, 2) && state.tightenIntMax(1, 2))

        repeat(64) {
            state.workLimit = state.work + 3
            try {
                assertTrue(state.factorAt(0).propagate(state, 0))
            } catch (_: FinitePropagationInterrupted) {
                return@repeat
            }
            assertEquals(3L, state.intDomains[2].min)
            return
        }
        error("The forward sweep never completed")
    }

    @Test
    fun `a changed start should invalidate the scanned prefix during a pause`() {
        val n = 12
        val factor = Cumulative(IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 2 }, 3)
        val state = recordingState(intProblem(Array(n) {
            if (it == 0) IntDomain(0, 1) else IntDomain(1, 100L + it)
        }, factor))
        state.workLimit = state.work + 3 * n + 4
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        check(state.setInt(0, 1))
        check(state.setInt(1, 1))
        state.workLimit = Long.MAX_VALUE

        assertFalse(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `undo of a partial profile should let short grants filter the opposite edge`() {
        val factor = Cumulative(intArrayOf(0, 1, 2), LongArray(3) { 2 }, longArrayOf(2, 2, 3), 3)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, factor))
        val root = state.mark()
        check(state.tightenIntMax(0, 2) && state.tightenIntMax(1, 2))
        state.workLimit = state.work + 10
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        state.undoTo(root)
        check(state.tightenIntMin(0, 8) && state.tightenIntMin(1, 8))
        repeat(128) {
            state.workLimit = state.work + 2
            try {
                assertTrue(state.factorAt(0).propagate(state, 0))
            } catch (_: FinitePropagationInterrupted) {
                return@repeat
            }
            assertEquals(IntDomain(0, 7), state.intDomains[2])
            return
        }
        error("The reverse sweep never completed")
    }
}
