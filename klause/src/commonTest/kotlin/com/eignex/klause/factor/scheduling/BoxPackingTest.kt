package com.eignex.klause.factor.scheduling

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BoxPackingTest {
    @Test
    fun `the only surviving order bounds both origins and the first length`() {
        val boxes = BoxPacking(3, intArrayOf(0, 3, 3, 1, 3, 3), intArrayOf(2, 4, 4, 4, 4, 4), false)
        val problem = intProblem(
            boxes, IntDomain(0, 2), IntDomain(2, 4), IntDomain(3, 5), IntDomain(0, 0), IntDomain(1, 1),
        )

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(1L, result.deductions.intMaxOrNull(0))
        assertEquals(3L, result.deductions.intMinOrNull(1))
        assertEquals(4L, result.deductions.intMaxOrNull(2))
    }

    @Test
    fun `a common size can vanish on both boxes in one repair`() {
        val boxes = BoxPacking(3, intArrayOf(0, 0, 0, 0, 0, 0), intArrayOf(1, 1, 1, 1, 1, 1), true)
        val problem = intProblem(boxes, IntDomain(0, 0), IntDomain(0, 1))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, 1L)
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        val move = Move.IntSet(1, 0L)
        assertTrue(move in sink.list)
        assertEquals(-1L, state.netDelta(move))
        state.apply(move)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `a shared face at the upper integer limit separates boxes of wide volume`() {
        val edge = Long.MAX_VALUE
        val boxes = BoxPacking(3, intArrayOf(0, 0, 0, 1, 0, 0), intArrayOf(1, 1, 1, 1, 1, 1), false)
        val problem = intProblem(boxes, IntDomain(0, 0), IntDomain(edge, edge))

        assertIs<PropagationResult.Implied>(problem.propagate())
    }
}
