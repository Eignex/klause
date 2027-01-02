package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DivModSupportsTest {
    @Test
    fun `one visit grant pauses a division filter and repeated grants find the conflict`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(52L, 57L),
            IntDomain(6L, 8L),
            IntDomain(7L, 8L),
            IntDomain(2L, 2L),
        )
        val state = PropagationState(problem, Assumptions.None)
        val factor = state.factorAt(0)
        state.workLimit = state.work + 1L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertTrue(state.work <= state.workLimit)

        var outcome: Boolean? = null
        for (attempt in 1..64) {
            state.workLimit = state.work + 4L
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
    fun `short grants pause and resume a variable divisor filter`() {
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
            sliced.workLimit = sliced.work + 4L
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
    fun `variable divisor filter should keep exactly the values some operand pair supports`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(10L, 15L).excludeValue(11L).excludeValue(12L).excludeValue(13L).excludeValue(14L),
            IntDomain(3L, 4L),
            IntDomain(0L, 10L),
            IntDomain(1L, 3L),
        )
        val state = PropagationState(problem, Assumptions.None)

        assertNull(state.runToFixpoint(allFactors = true))

        val kept = (0L..10L).filter { it in state.intDomains[2] }
        assertEquals(listOf(2L, 3L), kept)
        assertEquals(listOf(10L, 15L), (10L..15L).filter { it in state.intDomains[0] })
    }

    @Test
    fun `variable divisor filter should cost far less than trying every operand pair`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(1L, 40L),
            IntDomain(1L, 40L),
            IntDomain(0L, 40L),
            IntDomain(0L, 39L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        state.workLimit = state.work + 40L * 40L / 4L

        assertTrue(factor.propagate(state, 0))
    }

    @Test
    fun `short grants pause and resume a constant divisor filter`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 127L),
            IntDomain(0L, 63L),
            IntDomain(1L, 1L),
        )
        val state = recordingState(problem)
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

    @Test
    fun `backtracking above a division filter should recover wider output supports`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(0L, 63L),
            IntDomain(2L, 8L),
            IntDomain(0L, 31L),
            IntDomain(0L, 7L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        val root = state.mark()

        state.currentLevel = 1
        assertTrue(state.setInt(2, 5L))
        assertTrue(state.setInt(3, 1L))
        assertTrue(factor.propagate(state, 0))
        assertFalse(0L in state.intDomains[0])

        state.undoTo(root)
        state.currentLevel = 1
        assertTrue(state.setInt(2, 0L))
        assertTrue(state.setInt(3, 0L))
        assertTrue(factor.propagate(state, 0))
        assertEquals(IntDomain(0L, 0L), state.intDomains[0])
    }

    @Test
    fun `intervening domain change after a paused division filter should still prune completely`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(0L, 63L),
            IntDomain(1L, 8L),
            IntDomain(0L, 63L),
            IntDomain(0L, 7L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        assertTrue(factor.propagate(state, 0))

        state.currentLevel = 1
        assertTrue(state.setInt(1, 5L))
        state.workLimit = state.work + 16L
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        assertTrue(state.setInt(3, 3L))
        state.workLimit = Long.MAX_VALUE
        assertTrue(factor.propagate(state, 0))

        val direct = PropagationState(problem, Assumptions.None)
        assertTrue(direct.setInt(1, 5L))
        assertTrue(direct.setInt(3, 3L))
        assertNull(direct.runToFixpoint(allFactors = true))
        for (variable in direct.intDomains.indices) {
            assertEquals(direct.intDomains[variable], state.intDomains[variable])
        }
    }

    @Test
    fun `full long range output domain with a hole should not overflow division support filtering`() {
        val problem = intProblem(
            DivMod(0, bigIntOf(2), 1, 2),
            IntDomain(0L, 127L),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE).excludeValue(0L),
            IntDomain(0L, 1L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        state.workLimit = state.work + 2048L
        assertTrue(factor.propagate(state, 0))
        assertEquals(IntDomain(2L, 127L), state.intDomains[0])
        assertEquals(IntDomain(1L, 63L), state.intDomains[1])
    }

    @Test
    fun `interior deletion on a wide output domain should stay bounded without walking removed span`() {
        val big = 1_000_000_000_000L
        val problem = Problem(
            0,
            4,
            arrayOf(
                IntDomain(big, big + 1L),
                IntDomain(-1L, 1L),
                IntDomain(-2L * big, 2L * big),
                IntDomain(0L, 0L),
            ),
            arrayOf<Factor>(DivMod(0, 1, 2, 3)),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        assertTrue(factor.propagate(state, 0))
        assertEquals(IntDomain(-big - 1L, big + 1L), state.intDomains[2])

        state.currentLevel = 1
        assertTrue(state.excludeIntValue(2, big - 1L))
        state.workLimit = state.work + 256L
        assertTrue(factor.propagate(state, 0))
        assertTrue(state.work <= state.workLimit)
        assertEquals(IntDomain(big, big + 1L), state.intDomains[0])
    }

    @Test
    fun `lazy division explanations should prove an unsatisfiable model in search`() {
        val unsat = Problem(
            0,
            4,
            arrayOf(
                IntDomain(10L, 15L),
                IntDomain(3L, 5L),
                IntDomain(0L, 7L),
                IntDomain(0L, 4L),
            ),
            arrayOf<Factor>(
                DivMod(0, 1, 2, 3),
                DivMod(0, bigIntOf(2), 2, 3),
            ),
        )
        val unsatResult = BacktrackSolver(unsat.bake()).solve(
            BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(500L)),
        )
        assertIs<SolveResult.Unsat>(unsatResult)
    }

    @Test
    fun `lazy division explanations should preserve a valid witness in search`() {
        val sat = Problem(
            0,
            5,
            arrayOf(
                IntDomain(7L, 15L),
                IntDomain(4L, 5L),
                IntDomain(0L, 7L),
                IntDomain(0L, 4L),
                IntDomain(0L, 4L),
            ),
            arrayOf<Factor>(
                DivMod(0, 1, 2, 3),
                DivMod(0, bigIntOf(3), 2, 4),
            ),
        )
        val satResult = assertIs<SolveResult.Sat>(
            BacktrackSolver(sat.bake()).solve(
                BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(500L)),
            ),
        )
        val a = satResult.assignment.intValue(0)
        val b = satResult.assignment.intValue(1)
        val q = satResult.assignment.intValue(2)
        val r1 = satResult.assignment.intValue(3)
        val r2 = satResult.assignment.intValue(4)
        assertEquals(a / b, q)
        assertEquals(a % b, r1)
        assertEquals(a / 3L, q)
        assertEquals(a % 3L, r2)
    }

    @Test
    fun `fixed remainder filtering prunes unsupported divisors within a fraction of the pair count`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(1L, 20L).excludeValue(13L).excludeValue(17L),
            IntDomain(1L, 20L),
            IntDomain(1L, 20L),
            IntDomain(0L, 0L),
        )
        val state = recordingState(problem)
        state.workLimit = state.work + 18L * 20L / 4L
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertFalse(13L in state.intDomains[1])
        assertFalse(17L in state.intDomains[1])
        assertTrue(10L in state.intDomains[1])
    }

    @Test
    fun `fixed dividend filtering scans operand pairs directly and prunes unsupported outputs`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(17L, 17L),
            IntDomain(1L, 20L).excludeValue(17L),
            IntDomain(0L, 20L),
            IntDomain(0L, 19L),
        )
        val state = recordingState(problem)
        state.workLimit = state.work + 30L
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertFalse(16L in state.intDomains[2])
        assertTrue(17L in state.intDomains[2])
        assertTrue(0L in state.intDomains[3])
    }
}
