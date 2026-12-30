package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.DIV_MOD_MAX_CACHED_CELLS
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

    @Test
    fun `incremental division supports should avoid full rescans on narrowings and restore on undo`() {
        val problem = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(0L, 199L),
            IntDomain(1L, 16L),
            IntDomain(0L, 199L),
            IntDomain(0L, 15L),
        )
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        assertTrue(factor.propagate(state, 0))
        val root = state.mark()

        val uncached = recordingState(problem)
        uncached.divModSupportCells = DIV_MOD_MAX_CACHED_CELLS
        assertTrue(uncached.excludeIntValue(1, 16L))
        val uncachedBefore = uncached.work
        assertTrue(uncached.factorAt(0).propagate(uncached, 0))
        val uncachedWork = uncached.work - uncachedBefore

        state.currentLevel = 1
        assertTrue(state.excludeIntValue(1, 16L))
        val beforeFirstDelta = state.work
        assertTrue(factor.propagate(state, 0))
        val firstDeltaWork = state.work - beforeFirstDelta
        assertTrue(firstDeltaWork > 0L)
        assertTrue(firstDeltaWork * 4L < uncachedWork)

        assertTrue(state.setInt(1, 7L))
        assertTrue(state.setInt(3, 2L))
        assertTrue(factor.propagate(state, 0))
        val expected = PropagationState(problem, Assumptions.None)
        assertTrue(expected.excludeIntValue(1, 16L))
        assertTrue(expected.setInt(1, 7L))
        assertTrue(expected.setInt(3, 2L))
        assertNull(expected.runToFixpoint(allFactors = true))
        for (variable in expected.intDomains.indices) {
            assertEquals(expected.intDomains[variable], state.intDomains[variable])
        }

        state.undoTo(root)
        state.currentLevel = 1
        assertTrue(state.setInt(1, 16L))
        assertTrue(state.setInt(3, 15L))
        assertTrue(factor.propagate(state, 0))
        assertTrue(15L in state.intDomains[0])
        assertTrue(191L in state.intDomains[0])
        assertFalse(16L in state.intDomains[0])
    }

    @Test
    fun `backtracking above cached division construction should recover wider output supports`() {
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
    fun `intervening domain change after a paused incremental division scan should still prune completely`() {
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
}
