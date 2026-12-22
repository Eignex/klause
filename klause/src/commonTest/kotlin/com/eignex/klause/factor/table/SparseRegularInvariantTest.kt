package com.eignex.klause.factor.table

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.propagation.bake
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class SparseRegularInvariantTest {
    @Test
    fun `sparse distance should forget earlier trials and score every repeated position`() {
        val regular = SparseRegular(
            intArrayOf(0, 0), 3, intArrayOf(1, 2), longArrayOf(-2, -2), intArrayOf(2, 3), 1, intArrayOf(3),
        )
        val problem = Problem(0, 1, arrayOf(IntDomain(-2, 5)), listOf(regular))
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
