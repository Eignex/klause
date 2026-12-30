package com.eignex.klause.localsearch.factor.table

import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.lowering.Automaton
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class MddInvariantAutomatonTest {

    private fun endsWith2Factor(n: Int): Factor =
        Automaton.ofTable(2, 2, longArrayOf(1, 2, 1, 2), 1, intArrayOf(2)).toMdd(IntArray(n) { it })

    @Test
    fun `reinitialization should forget accepting paths from the previous assignment`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 2) }, arrayOf(endsWith2Factor(2)))
        val state = LocalSearchState(problem.bake(), Random(7))
        state.assignAndRecompute(1, 2)

        state.assignment.setInt(1, 1)
        state.recompute()

        assertEquals(1L, state.cost)
        assertEquals(0, state.factors[0].deltaIfIntSet(state, 0, 0, 2))
        assertEquals(-1, state.factors[0].deltaIfIntSet(state, 0, 1, 2))
    }

    @Test
    fun `incremental degree and delta should match a full recompute over a stream of moves`() {
        val n = 5
        val problem = intProblem(endsWith2Factor(n), *Array(n) { IntDomain(1, 2) })
        val state = LocalSearchState(problem.bake(), Random(7))
        for (i in 0 until n) state.assignment.setInt(i, 1)
        state.recompute()
        val moves = listOf(4 to 2L, 4 to 1L, 2 to 2L, 4 to 2L, 4 to 2L, 0 to 2L)
        for ((step, move) in moves.withIndex()) {
            val (v, nv) = move
            val before = state.factors[0].violationDegree(state, 0)
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, nv)
            state.apply(Move.IntSet(v, nv))
            val after = state.factors[0].violationDegree(state, 0)
            assertEquals(after - before, predicted, "step $step")
            val fresh = LocalSearchState(problem.bake(), Random(0))
            for (k in 0 until n) fresh.assignment.setInt(k, state.assignment.intValue(k))
            fresh.recompute()
            assertEquals(
                fresh.factors[0].violationDegree(fresh, 0),
                state.factors[0].violationDegree(state, 0),
                "step $step",
            )
        }
    }

    @Test
    fun `automaton distance should forget earlier trials and score every repeated position`() {
        val automaton = Automaton(3, longArrayOf(0, -2, 1, 1, -2, 2), 0, intArrayOf(2))
        val problem = Problem(0, 1, arrayOf(IntDomain(-2, 5)), listOf(automaton.toMdd(intArrayOf(0, 0))))
        val state = LocalSearchState(problem.bake(), Random(7))
        state.assignment.setInt(0, 5)
        state.recompute()
        val factor = state.factors[0]
        assertEquals(-2, factor.deltaIfIntSet(state, 0, 0, -2))
        assertEquals(0, factor.deltaIfIntSet(state, 0, 0, 1))

        state.apply(Move.IntSet(0, -2))

        assertEquals(0L, state.cost)
        assertEquals(2, factor.deltaIfIntSet(state, 0, 0, 5))
    }
}
