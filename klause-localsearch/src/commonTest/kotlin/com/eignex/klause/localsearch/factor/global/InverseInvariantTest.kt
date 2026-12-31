package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class InverseInvariantTest {

    private val f = intArrayOf(0, 1, 2)
    private val g = intArrayOf(3, 4, 5)

    private fun problem(): Problem = intProblem(Inverse(f, g, fOffset = 0, gOffset = 0), *Array(6) { IntDomain(0, 2) })

    @Test
    fun `self-inverse structured moves should preserve the involution`() {
        val vars = intArrayOf(0, 1, 2, 3)
        val problem = intProblem(Inverse(f = vars, g = vars), *Array(4) { IntDomain(0, 3) })
        val starts = listOf(intArrayOf(0, 1, 2, 3), intArrayOf(1, 0, 3, 2))
        fun seeded(start: IntArray, seed: Long): LocalSearchState {
            val state = LocalSearchState(problem.bake(), Random(seed))
            for (i in 0 until 4) state.assignment.setInt(i, start[i].toLong())
            state.recompute()
            return state
        }
        var moves = 0
        for (start in starts) {
            val state = seeded(start, 1L)
            assertEquals(0L, state.cost)
            val sink = MoveSink()
            state.factors[0].proposeStructuredMoves(state, 0, sink)
            for (m in sink.list) {
                moves++
                val check = seeded(start, 0)
                check.apply(m)
                assertEquals(0L, check.cost, "$m")
            }
        }
        assertTrue(moves > 0)
    }

    @Test
    fun `delta should predict degree change on corrective assignment`() {
        val p = problem()
        val state = LocalSearchState(p.bake(), Random(0))
        state.assignAndRecompute(0, 1, 2, 2, 1, 2)
        assertTrue(state.factors[0].isViolated(state, 0))
        val before = state.factors[0].violationDegree(state, 0)
        val delta = state.factors[0].deltaIfIntSet(state, 0, 3, 0)
        state.apply(Move.IntSet(3, 0))
        val after = state.factors[0].violationDegree(state, 0)
        assertEquals(after - before, delta)
    }
}
