package com.eignex.klause.factor.global

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.bake
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SymmetricAllDifferentInvariantTest {

    private fun problem(size: Int = 3, offset: Int = 0): Problem = Problem(
        numBoolVars = 0,
        numIntVars = size,
        intDomains = Array(size) { IntDomain(offset.toLong(), offset.toLong() + size - 1) },
        factors = arrayOf<Factor>(SymmetricAllDifferent(xs = IntArray(size) { it }, indexOffset = offset)),
    )

    @Test
    fun `identity at the largest int offset should score zero`() {
        val offset = Int.MAX_VALUE.toLong()
        val state = LocalSearchState(LocalSearchModel.open(problem(size = 2, offset = Int.MAX_VALUE)), Random(0))
        state.assignment.setInt(0, offset)
        state.assignment.setInt(1, offset + 1)
        state.recompute()

        assertEquals(0L, state.cost)
    }

    @Test
    fun `a mirror outside the offset range should increase the violation degree`() {
        val offset = Int.MAX_VALUE.toLong()
        val state = LocalSearchState(LocalSearchModel.open(problem(size = 2, offset = Int.MAX_VALUE)), Random(0))
        state.assignment.setInt(0, offset)
        state.assignment.setInt(1, offset + 1)
        state.recompute()

        val delta = state.factors[0].deltaIfIntSet(state, 0, 1, Int.MIN_VALUE.toLong())

        assertEquals(1, delta)
    }

    @Test
    fun `seeding should construct the identity beyond the largest int`() {
        val offset = Int.MAX_VALUE.toLong()
        val state = LocalSearchState(LocalSearchModel.open(problem(size = 2, offset = Int.MAX_VALUE)), Random(0))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        assertEquals(listOf(offset, offset + 1), (0..1).map { state.assignment.intValue(it) })
    }

    @Test
    fun `repair should propose a mirror beyond the largest int`() {
        val offset = Int.MAX_VALUE.toLong()
        val state = LocalSearchState(LocalSearchModel.open(problem(size = 2, offset = Int.MAX_VALUE)), Random(0))
        state.assignment.setInt(0, offset)
        state.assignment.setInt(1, offset)
        state.recompute()
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertTrue(Move.IntSet(1, offset + 1) in sink.list)
    }

    @Test
    fun `structured moves should transpose fixed points beyond the largest int`() {
        val offset = Int.MAX_VALUE.toLong()
        val state = LocalSearchState(LocalSearchModel.open(problem(size = 2, offset = Int.MAX_VALUE)), Random(0))
        state.assignment.setInt(0, offset)
        state.assignment.setInt(1, offset + 1)
        state.recompute()
        val sink = MoveSink()

        state.factors[0].proposeStructuredMoves(state, 0, sink)

        assertTrue(sink.list.filterIsInstance<Move.Compound>().any {
            it.parts.toSet() == setOf(Move.IntSet(0, offset + 1), Move.IntSet(1, offset))
        })
    }

    @Test
    fun `delta should predict degree change on corrective assignment`() {
        val p = problem()
        val state = LocalSearchState(p.bake(), Random(0))
        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 2)
        state.assignment.setInt(2, 0)
        state.recompute()
        val before = state.factors[0].violationDegree(state, 0)
        val delta = state.factors[0].deltaIfIntSet(state, 0, 2, 2)
        state.apply(Move.IntSet(2, 2))
        val after = state.factors[0].violationDegree(state, 0)
        assertEquals(after - before, delta)
    }
}
