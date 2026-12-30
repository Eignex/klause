package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.completePendingFiniteMutation
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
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

class TablePropagatorGrantTest {

    @Test
    fun `short grants finish cold indexed table filtering and match unrestricted domains`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 511) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2 * 2).toLong() })),
        )
        val reference = PropagationState(problem, Assumptions.None)
        assertNull(reference.runToFixpoint(allFactors = true))

        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        repeat(512) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        for (col in 0..1) {
            assertEquals(256L, state.intDomains[col].valueCount)
            assertEquals(reference.intDomains[col], state.intDomains[col])
        }
    }

    @Test
    fun `short grants finish cold wide interval table filtering`() {
        val base = 5_000_000_000L
        val tuples = LongArray(512) { cell ->
            val row = cell / 2
            base + row * 2L
        }
        val hi = LongArray(512) { cell ->
            val row = cell / 2
            base + row * 2L
        }
        val problem = Problem(
            0, 2, Array(2) { IntDomain(base, base + 511L) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), tuples, hi = hi)),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        repeat(512) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        for (col in 0..1) {
            assertEquals(256L, state.intDomains[col].valueCount)
            assertTrue(base in state.intDomains[col])
            assertFalse((base + 1L) in state.intDomains[col])
            assertTrue((base + 510L) in state.intDomains[col])
        }
    }

    @Test
    fun `direct single-unit grants make progress through cold table preparation and sweep`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 127) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(128) { (it / 2 * 2).toLong() })),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        val factor = state.factorAt(0)
        var finished = false
        var steps = 0

        while (!finished && steps < 4_000) {
            steps++
            state.workLimit = state.work + 1
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
            } catch (_: FinitePropagationInterrupted) {
                state.workLimit = Long.MAX_VALUE
                if (state.pendingFiniteMutation != null) state.completePendingFiniteMutation()
            }
        }

        assertTrue(finished)
        for (col in 0..1) assertEquals(64L, state.intDomains[col].valueCount)
    }

    @Test
    fun `a domain change on a watched column invalidates a paused table sweep`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 255) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2).toLong() })),
        )
        val state = rootPropagatedState(problem, resumable = true)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 0L))
        state.beginSeedFixpoint().forEach { }
        // First short grant trips the resumable path; second pauses inside the sweep after visiting low rows.
        repeat(2) {
            state.workLimit = state.work + 64
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            assertTrue(state.rootFixpointPending)
        }
        check(state.tightenIntMin(0, 128L))

        repeat(256) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(128, 255), state.intDomains[0])
        assertEquals(IntDomain(128, 255), state.intDomains[1])
    }

    @Test
    fun `undo during cold preparation and paused sweep preserves sibling branch supports`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 255) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2).toLong() })),
        )
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true, skipExpensiveBake = true))
        state.undoLogging = true
        val root = state.mark()

        state.currentLevel = 1
        check(state.tightenIntMax(0, 63L))
        state.beginSeedFixpoint().forEach { }
        repeat(10) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }
        assertTrue(state.rootFixpointPending)

        state.undoTo(root)
        state.currentLevel = 1
        check(state.tightenIntMin(0, 192L))
        state.beginSeedFixpoint().forEach { }
        repeat(256) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(192, 255), state.intDomains[1])
    }

    @Test
    fun `warm search filtering with short grants finishes and prunes unsupported values`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 255) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2).toLong() })),
        )
        val state = rootPropagatedState(problem, resumable = true)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        for (odd in 1L..255L step 2L) check(state.excludeIntValue(0, odd))
        state.beginSeedFixpoint().forEach { }

        repeat(256) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(128L, state.intDomains[1].valueCount)
        assertFalse(1L in state.intDomains[1])
        assertTrue(2L in state.intDomains[1])
    }

    @Test
    fun `resumed short-grant exclusions cite the exact premises from the paused search run`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 255) },
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(512) { (it / 2).toLong() })),
        )
        val state = rootPropagatedState(problem, resumable = true)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        for (odd in 1L..255L step 2L) check(state.excludeIntValue(0, odd))
        state.beginSeedFixpoint().forEach { }
        var grants = 0

        repeat(256) {
            if (state.rootFixpointPending) {
                grants++
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertTrue(grants > 2)
        state.workLimit = Long.MAX_VALUE
        assertEquals(listOf(Triple(0, AtomKind.LE, 254L)), state.citedAtoms(state.intMaxAntecedents[1]))
        for (odd in listOf(1L, 127L, 253L)) {
            assertEquals(listOf(Triple(0, AtomKind.EQ, odd)), state.citedAtoms(state.holeReasonFor(1, odd)))
        }
    }

    @Test
    fun `aliased table columns still detect conflict under short grants`() {
        val tuples = LongArray(256 * 2) { cell ->
            val row = cell / 2
            if (row < 128) {
                if (cell % 2 == 0) 0L else 1L
            } else {
                if (cell % 2 == 0) 1L else 2L
            }
        }
        val problem = intProblem(Table(intArrayOf(0, 0), tuples), IntDomain(0, 2))
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        var conflict: IntArray? = null

        repeat(512) {
            if (conflict == null && state.rootFixpointPending) {
                state.workLimit = state.work + 64
                conflict = state.advanceRootFixpoint(ExecutionControl.Never)
            }
        }

        assertNotNull(conflict)
    }

    @Test
    fun `grouped tables sharing a relation finish under short grants`() {
        val relation = LongArray(512) { (it / 2 * 2).toLong() }
        val problem = intProblem(
            Array(4) { IntDomain(0, 511) },
            Table(intArrayOf(0, 1), relation),
            Table(intArrayOf(2, 3), relation),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        repeat(512) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        for (v in 0..3) assertEquals(256L, state.intDomains[v].valueCount)
    }

    @Test
    fun `unrelated factor wakes between short grants do not stall a paused table sweep`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 511), IntDomain(0, 511), IntDomain(0, 5), IntDomain(0, 5)),
            Table(intArrayOf(0, 1), LongArray(512) { (it / 2 * 2).toLong() }),
            Table(intArrayOf(2, 3), longArrayOf(1, 1, 2, 2)),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        repeat(512) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(256L, state.intDomains[0].valueCount)
        assertEquals(256L, state.intDomains[1].valueCount)
        assertEquals(IntDomain(1, 2), state.intDomains[2])
        assertEquals(IntDomain(1, 2), state.intDomains[3])
    }

    @Test
    fun `a paused table sweep resumes after an unrelated table runs`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 255), IntDomain(0, 255), IntDomain(0, 3), IntDomain(0, 3)),
            Table(intArrayOf(0, 1), LongArray(512) { (it / 2 * 2).toLong() }),
            Table(intArrayOf(2, 3), longArrayOf(0, 0, 2, 2)),
        )
        val state = recordingState(problem)
        state.currentFactor = 0
        state.workLimit = state.work + 64
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        state.workLimit = Long.MAX_VALUE
        state.currentFactor = 1
        assertTrue(state.factorAt(1).propagate(state, 1))
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(128L, state.intDomains[0].valueCount)
        assertEquals(128L, state.intDomains[1].valueCount)
        assertEquals(IntDomain(0, 2).excludeValue(1), state.intDomains[2])
    }
}
