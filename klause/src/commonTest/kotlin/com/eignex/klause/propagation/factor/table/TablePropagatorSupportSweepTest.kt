package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.intdomain.SurvivorsDomain
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class TablePropagatorSupportSweepTest {

    @Test
    fun `early full support retires columns and reduces sweep work for ground and interval tables`() {
        val arity = 10
        val survivingRows = 256
        val rows = survivingRows + 1
        val xs = IntArray(arity) { it }
        val earlyTuples = LongArray(rows * arity) { cell ->
            val r = cell / arity
            val c = cell % arity
            if (c == 0) {
                if (r == survivingRows) 1L else 0L
            } else {
                if (r == 1) 1L else 0L
            }
        }
        val lateTuples = LongArray(rows * arity) { cell ->
            val r = cell / arity
            val c = cell % arity
            if (c == 0) {
                if (r == survivingRows) 1L else 0L
            } else {
                if (r == survivingRows - 1) 1L else 0L
            }
        }

        for (interval in listOf(false, true)) {
            val earlyState = rootPropagatedState(
                intProblem(
                    Table(xs, earlyTuples, hi = if (interval) earlyTuples else null),
                    *Array(arity) { IntDomain(0, 1) },
                ),
            )
            val lateState = rootPropagatedState(
                intProblem(
                    Table(xs, lateTuples, hi = if (interval) lateTuples else null),
                    *Array(arity) { IntDomain(0, 1) },
                ),
            )

            earlyState.currentLevel = 1
            lateState.currentLevel = 1
            check(earlyState.tightenIntMax(0, 0L))
            check(lateState.tightenIntMax(0, 0L))
            val earlyBefore = earlyState.work
            assertNull(earlyState.runToFixpoint(allFactors = false))
            val earlySweepWork = earlyState.work - earlyBefore

            val lateBefore = lateState.work
            assertNull(lateState.runToFixpoint(allFactors = false))
            val lateSweepWork = lateState.work - lateBefore

            assertTrue(earlySweepWork < lateSweepWork)
            for (col in 1 until arity) {
                assertEquals(IntDomain(0, 1), earlyState.intDomains[col])
                assertEquals(IntDomain(0, 1), lateState.intDomains[col])
            }
        }
    }

    @Test
    fun `column retirement still filters trailing dead rows and restores them after undo`() {
        val tuples = longArrayOf(
            // First two rows fully support columns 1 and 2 while x0 = 0.
            0, 0, 0,
            0, 1, 1,
            // Trailing rows require x0 = 1 and carry values 2 and 3 in later checks.
            1, 0, 2,
            1, 1, 3,
        )
        for (interval in listOf(false, true)) {
            val problem = intProblem(
                Table(intArrayOf(0, 1, 2), tuples, hi = if (interval) tuples else null),
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(0, 3),
            )
            val state = rootPropagatedState(problem)
            val root = state.mark()

            // Level 1: x0 = 0 retires col 1 immediately; trailing rows must still be filtered out.
            state.currentLevel = 1
            check(state.tightenIntMax(0, 0L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(0, 1), state.intDomains[1])
            assertEquals(IntDomain(0, 1), state.intDomains[2])

            // Level 2: narrowing col 1 to 1 must leave only (0, 1, 1), not the already-filtered (1, 1, 3).
            val level1 = state.mark()
            state.currentLevel = 2
            check(state.tightenIntMin(1, 1L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(1, 1), state.intDomains[2])

            // Undo to level 1 and check conflict with x2 = 2.
            state.undoTo(level1)
            state.currentLevel = 2
            assertFalse(state.tightenIntMin(2, 2L))

            // Undo to root and switch to sibling branch x0 = 1; trailing rows must be restored.
            state.undoTo(root)
            state.currentLevel = 1
            check(state.tightenIntMin(0, 1L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(0, 1), state.intDomains[1])
            assertEquals(IntDomain(2, 3), state.intDomains[2])

            // Further narrow col 1 on sibling branch to confirm baseline tracking after undo.
            state.currentLevel = 2
            check(state.tightenIntMax(1, 0L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(2, 2), state.intDomains[2])
        }
    }

    @Test
    fun `interval column retirement across word boundaries and sparse domains preserves exact pruning`() {
        val sparse = SurvivorsDomain(0, 130, longArrayOf(0, 63, 64, 130))
        val lo = longArrayOf(
            // col 0: unsupported 2; col 1: wildcard; col 2: multi-word full coverage; col 3: sparse; col 4: prunes 1.
            0, -5, 0, 0, 0,
            1, 0, 64, 64, 2,
            0, 1, 30, 130, 0,
        )
        val hi = longArrayOf(
            0, 200, 63, 63, 0,
            1, 1, 130, 64, 2,
            0, 1, 90, 130, 0,
        )
        val problem = intProblem(
            Table(intArrayOf(0, 1, 2, 3, 4), lo, hi = hi),
            IntDomain(0, 2),
            IntDomain(0, 5),
            IntDomain(0, 130),
            sparse,
            IntDomain(0, 2),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(IntDomain(0, 1), state.intDomains[0])
        assertEquals(IntDomain(0, 5), state.intDomains[1])
        assertEquals(IntDomain(0, 130), state.intDomains[2])
        assertEquals(sparse, state.intDomains[3])
        assertEquals(IntDomain(0, 2).excludeValue(1L), state.intDomains[4])
    }

    @Test
    fun `short grants finish bitset sweep and pruning after out of order column retirement`() {
        val rows = 160
        val arity = 5
        val lo = LongArray(rows * arity) { cell ->
            val r = cell / arity
            when (cell % arity) {
                0 -> (r % 3).toLong() // supports 0..2 out of 0..3 -> stays active
                1 -> (r % 2).toLong() // retires on row 1
                2 -> if (r == 0) 0L else 1L // retires on row 1 (swapped with col 4)
                3 -> (r % 2).toLong() // retires on row 1
                else -> (r % 2 * 2).toLong() // supports 0 and 2 out of 0..3 -> stays active
            }
        }
        for (interval in listOf(false, true)) {
            val table = Table(IntArray(arity) { it }, lo, hi = if (interval) lo else null)
            val domains = arrayOf(
                IntDomain(0, 3),
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(0, 3),
            )
            val reference = PropagationState(intProblem(table, *domains), Assumptions.None)
            assertNull(reference.runToFixpoint(allFactors = true))

            val state = PropagationState(intProblem(table, *domains), Assumptions.None)
            state.beginRootFixpoint().forEach { }
            repeat(512) {
                if (state.rootFixpointPending) {
                    state.workLimit = state.work + 24
                    assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
                }
            }

            assertFalse(state.rootFixpointPending)
            for (col in 0 until arity) {
                assertEquals(reference.intDomains[col], state.intDomains[col])
            }
        }
    }

    @Test
    fun `single unit grants resume after undo and changed column feasibility detects conflict`() {
        val rows = 64
        val lo = LongArray(rows * 3) { cell ->
            val r = cell / 3
            when (cell % 3) {
                0 -> (r % 2).toLong()
                1 -> (r / 32).toLong()
                else -> if (r < 32) (r % 2).toLong() else 2L
            }
        }
        val problem = intProblem(
            Table(intArrayOf(0, 1, 2), lo, hi = lo),
            IntDomain(0, 1),
            IntDomain(0, 1),
            IntDomain(0, 2),
        )
        val state = rootPropagatedState(problem, resumable = true)
        val root = state.mark()

        state.levelToDecisionVar.add(1)
        state.currentLevel = 1
        check(state.tightenIntMax(1, 0L))
        state.beginSeedFixpoint().forEach { }
        var steps = 0
        while (state.rootFixpointPending && steps < 4_000) {
            steps++
            state.workLimit = state.work + 1
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        }
        assertFalse(state.rootFixpointPending)
        assertTrue(steps > 10)
        assertEquals(IntDomain(0, 1), state.intDomains[2])

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        state.currentLevel = 1
        check(state.tightenIntMin(1, 1L))
        check(state.tightenIntMax(2, 1L))
        assertNotNull(state.runToFixpoint(allFactors = false))
    }
}
