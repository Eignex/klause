package com.eignex.klause.localsearch.factor.bool

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class XorInvariantTest {

    @Test
    fun `var with even occurrence count should have zero delta and no repair proposal`() {
        val factor = Xor(
            intArrayOf(Lit.make(0, true), Lit.make(0, true), Lit.make(1, true)),
            targetParity = 1,
        )
        val problem = Problem(2, 0, emptyArray(), listOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        for (v in 0..1) state.assignment.setBool(v, false)
        state.recompute()
        assertEquals(0, state.factors[0].deltaIfBoolFlipped(state, 0, 0))
        val sink = MoveSink()
        state.factors[0].proposeRepairMoves(state, 0, sink)
        val proposed = sink.list.filterIsInstance<Move.BoolFlip>().map { it.varId }.toSet()
        assertFalse(0 in proposed, "$proposed")
        assertTrue(1 in proposed)
    }
}
