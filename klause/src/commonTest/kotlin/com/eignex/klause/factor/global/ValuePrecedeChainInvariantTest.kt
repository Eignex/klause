package com.eignex.klause.factor.global

import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ValuePrecedeChainInvariantTest {

    @Test
    fun `chain invariant should score out of order and covered shortfalls accurately`() {
        val state = LocalSearchState(intColumns(*Array(4) { IntDomain(0, 3) }).bake(), Random(0))
        val uncovered = ValuePrecedeChainInvariant(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = false)
        val covered = ValuePrecedeChainInvariant(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true)

        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(2, 3)
        state.assignment.setInt(3, 1)
        assertEquals(2, uncovered.violationDegree(state, 0))
        assertEquals(4, covered.violationDegree(state, 0))

        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 0)
        state.assignment.setInt(2, 2)
        state.assignment.setInt(3, 0)
        assertFalse(uncovered.isViolated(state, 0))
        assertEquals(1, covered.violationDegree(state, 0))

        state.assignment.setInt(3, 3)
        assertFalse(covered.isViolated(state, 0))
    }

    @Test
    fun `duplicate chain values and repeated variables should score consistently`() {
        val state = LocalSearchState(intColumns(*Array(3) { IntDomain(0, 3) }).bake(), Random(0))
        val dupValues = ValuePrecedeChainInvariant(longArrayOf(0, 2, 2), intArrayOf(0, 1, 2))
        state.assignment.setInt(0, 2)
        state.assignment.setInt(1, 0)
        state.assignment.setInt(2, 2)
        assertEquals(2, dupValues.violationDegree(state, 0))
        assertEquals(-1, dupValues.deltaIfIntSet(state, 0, intVar = 0, newValue = 0))

        val dupVars = ValuePrecedeChainInvariant(longArrayOf(1, 2), intArrayOf(0, 0, 1))
        state.assignment.setInt(0, 2)
        state.assignment.setInt(1, 1)
        assertTrue(dupVars.isViolated(state, 0))
        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 2)
        assertFalse(dupVars.isViolated(state, 0))
    }

    @Test
    fun `committed cost should match delta after applying repair move`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            *Array(4) { IntDomain(0, 3) },
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(0, 2, 0, 3)
        val before = state.cost
        val predicted = state.netDelta(Move.IntSet(0, 1))

        state.apply(Move.IntSet(0, 1))

        assertEquals(-before, predicted)
        assertEquals(0L, state.cost)
        assertEquals(state.factors[0].violationDegree(state, 0), state.factorDegree[0])
        state.recompute()
        assertEquals(0L, state.cost)
    }

    @Test
    fun `seed feasible and wide domain structured moves should stay sound and bounded`() {
        val coveredProblem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            IntDomain(0, 1),
            IntDomain(0, 2),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        val coveredState = LocalSearchState(coveredProblem.bake(), Random(0))
        assertTrue(coveredState.factors[0].seedFeasible(coveredState, 0))
        assertFalse(coveredState.factors[0].isViolated(coveredState, 0))

        val wide = IntDomain(-1_000_000_000L, 1_000_000_000L)
        val wideProblem = Problem(
            0,
            3,
            arrayOf(wide, wide, wide),
            arrayOf(ValuePrecedeChain(longArrayOf(1L, 2L, 3L), intArrayOf(0, 1, 2))),
        )
        val wideState = LocalSearchState(LocalSearchModel.open(wideProblem), Random(0))
        wideState.assignAndRecompute(0L, 3L, 0L)
        wideState.factors[0].proposeRepairMoves(wideState, 0, wideState.moveSink)
        assertTrue(wideState.moveSink.list.isNotEmpty())
        wideState.moveSink.clear()
        wideState.factors[0].proposeStructuredMoves(wideState, 0, wideState.moveSink)
        assertTrue(wideState.moveSink.list.isNotEmpty())
    }
}
