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
    fun `uncovered chain invariant should score only out of order occurrences`() {
        val state = LocalSearchState(intColumns(*Array(4) { IntDomain(0, 3) }).bake(), Random(0))
        val invariant = ValuePrecedeChainInvariant(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = false)

        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(2, 3)
        state.assignment.setInt(3, 1)
        assertEquals(2, invariant.violationDegree(state, 0))

        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 0)
        state.assignment.setInt(2, 2)
        state.assignment.setInt(3, 0)
        assertFalse(invariant.isViolated(state, 0))
    }

    @Test
    fun `covered chain invariant should add uncovered chain shortfall to violation degree`() {
        val state = LocalSearchState(intColumns(*Array(4) { IntDomain(0, 3) }).bake(), Random(0))
        val invariant = ValuePrecedeChainInvariant(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true)

        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 0)
        state.assignment.setInt(2, 2)
        state.assignment.setInt(3, 0)
        assertEquals(1, invariant.violationDegree(state, 0))

        state.assignment.setInt(3, 3)
        assertFalse(invariant.isViolated(state, 0))
    }

    @Test
    fun `duplicate chain values should count every cyclic suffix occurrence as a violation`() {
        val state = LocalSearchState(intColumns(*Array(3) { IntDomain(0, 3) }).bake(), Random(0))
        val invariant = ValuePrecedeChainInvariant(longArrayOf(0, 2, 2), intArrayOf(0, 1, 2))
        state.assignment.setInt(0, 2)
        state.assignment.setInt(1, 0)
        state.assignment.setInt(2, 2)

        assertEquals(2, invariant.violationDegree(state, 0))
        assertEquals(-1, invariant.deltaIfIntSet(state, 0, intVar = 0, newValue = 0))
    }

    @Test
    fun `repeated sequence variables should score using first occurrences`() {
        val state = LocalSearchState(intColumns(*Array(2) { IntDomain(0, 3) }).bake(), Random(0))
        val invariant = ValuePrecedeChainInvariant(longArrayOf(1, 2), intArrayOf(0, 0, 1))

        state.assignment.setInt(0, 2)
        state.assignment.setInt(1, 1)
        assertTrue(invariant.isViolated(state, 0))

        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 2)
        assertFalse(invariant.isViolated(state, 0))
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
    fun `seed feasible should construct a valid assignment for a covered chain`() {
        val problem = intProblem(
            ValuePrecedeChain(longArrayOf(1, 2, 3), intArrayOf(0, 1, 2, 3), covered = true),
            IntDomain(0, 1),
            IntDomain(0, 2),
            IntDomain(0, 3),
            IntDomain(0, 3),
        )
        val state = LocalSearchState(problem.bake(), Random(0))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        assertFalse(state.factors[0].isViolated(state, 0))
    }

    @Test
    fun `wide domain repair and structured moves should stay bounded`() {
        val wide = IntDomain(-1_000_000_000L, 1_000_000_000L)
        val problem = Problem(
            0,
            3,
            arrayOf(wide, wide, wide),
            arrayOf(ValuePrecedeChain(longArrayOf(1L, 2L, 3L), intArrayOf(0, 1, 2))),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, 3L, 0L)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        assertTrue(state.moveSink.list.isNotEmpty())
        state.moveSink.clear()

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)
        assertTrue(state.moveSink.list.isNotEmpty())
    }
}
