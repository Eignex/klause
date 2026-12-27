package com.eignex.klause.factor.scheduling

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DiffnInvariantTest {

    // Probing and apply share the affected-pair formula, so only a full recount can catch a shared error.
    private fun assertDeltaMatchesRecompute(
        numIntVars: Int,
        domains: Array<IntDomain>,
        factor: Diffn,
        moves: List<Pair<Int, Long>>,
    ) {
        val problem = Problem(0, numIntVars, domains, listOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.recompute()
        for ((step, move) in moves.withIndex()) {
            val (v, nv) = move
            val before = state.factors[0].violationDegree(state, 0)
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, nv)
            state.apply(Move.IntSet(v, nv))
            val after = state.factors[0].violationDegree(state, 0)
            assertEquals(after - before, predicted, "step $step: set v=$v to $nv")
        }
    }

    @Test
    fun `deltaIfIntSet should match full recompute with constant sizes`() {
        assertDeltaMatchesRecompute(
            numIntVars = 8,
            domains = Array(8) { IntDomain(0, 4) },
            factor = Diffn(
                xs = intArrayOf(0, 1, 2, 3),
                ys = intArrayOf(4, 5, 6, 7),
                widths = longArrayOf(2, 1, 2, 1),
                heights = longArrayOf(1, 2, 2, 1),
            ),
            moves = listOf(1 to 2L, 6 to 2L, 3 to 3L, 4 to 1L, 1 to 1L, 6 to 1L),
        )
    }

    @Test
    fun `deltaIfIntSet should match full recompute with variable sizes`() {
        val domains = Array(16) { if (it < 8) IntDomain(0, 4) else IntDomain(1, 3) }
        assertDeltaMatchesRecompute(
            numIntVars = 16,
            domains = domains,
            factor = Diffn(
                xs = intArrayOf(0, 1, 2, 3),
                ys = intArrayOf(4, 5, 6, 7),
                widths = LongArray(4),
                heights = LongArray(4),
                widthVars = intArrayOf(8, 9, 10, 11),
                heightVars = intArrayOf(12, 13, 14, 15),
            ),
            moves = listOf(8 to 3L, 1 to 2L, 8 to 2L, 13 to 3L, 6 to 2L, 13 to 2L, 5 to 1L),
        )
    }

    @Test
    fun `2d bottom left fill seeding should pack rectangles inside a tight box`() {
        // Four 2x2 squares in a 4x4 box: a 1D x-strip needs width 8 and fails, 2D BLF packs all four at (0..2, 0..2).
        val factor = Diffn(
            xs = intArrayOf(0, 1, 2, 3),
            ys = intArrayOf(4, 5, 6, 7),
            widths = longArrayOf(2, 2, 2, 2),
            heights = longArrayOf(2, 2, 2, 2),
        )
        val problem = Problem(0, 8, Array(8) { IntDomain(0, 2) }, listOf(factor)).bake()
        val state = LocalSearchState(problem, Random(0))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        state.recompute()
        assertEquals(0L, state.cost)
    }

    @Test
    fun `structured diffn swaps should preserve feasibility for unequal sizes`() {
        val factor = Diffn(
            xs = intArrayOf(0, 1, 2),
            ys = intArrayOf(3, 4, 5),
            widths = longArrayOf(2, 1, 1),
            heights = longArrayOf(2, 1, 1),
        )
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 4) }, listOf(factor)).bake()
        val state = LocalSearchState(problem, Random(3))
        state.assignment.setInt(0, 0L)
        state.assignment.setInt(3, 0L)
        state.assignment.setInt(1, 3L)
        state.assignment.setInt(4, 0L)
        state.assignment.setInt(2, 0L)
        state.assignment.setInt(5, 3L)
        state.recompute()
        assertEquals(0L, state.cost)
        val sink = MoveSink()
        repeat(8) { state.factors[0].proposeStructuredMoves(state, 0, sink) }
        for (move in sink.list) {
            val check = LocalSearchState(problem, Random(0))
            for (v in 0 until 6) check.assignment.setInt(v, state.assignment.intValue(v))
            check.recompute()
            check.apply(move)
            assertEquals(0L, check.cost, "$move")
        }
    }
}
