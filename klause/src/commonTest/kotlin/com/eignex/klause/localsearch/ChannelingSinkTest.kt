package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ChannelingSinkTest {
    @Test
    fun `additional pins should leave the driving move alone`() {
        val sink = ChannelingSink(3, 10)
        sink.pin(3)
        sink.pin(0)

        assertTrue(sink.isPinned(3))
        assertTrue(sink.isPinned(0))
        assertFalse(sink.isPinned(1))
        assertEquals(Move.IntSet(3, 10), sink.toMove())
    }

    @Test
    fun `channel parts should preserve the driver and first indicator order`() {
        val sink = ChannelingSink(2, 1)
        sink.addIndicatorFlip(4)
        sink.add(Move.IntSet(5, 0))
        sink.addIndicatorFlip(4)

        assertEquals(Move.Compound(listOf(Move.IntSet(2, 1), Move.BoolFlip(4), Move.IntSet(5, 0))), sink.toMove())
    }

    @Test
    fun `binary channels should track the final parity of repeated indicator flips`() {
        for ((indicator, direct) in listOf(false to 1, false to 2, false to 3, true to 0, true to 1, true to 2)) {
            val problem = intProblem(
                arrayOf(IntDomain(0, 2), IntDomain(0, 1)),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                numBoolVars = 1,
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignment.setInt(1, 0)
            state.assignment.setBool(0, false)
            state.recompute()
            val sink = ChannelingSink(0, 1)
            if (indicator) sink.addIndicatorFlip(0)
            repeat(direct) { sink.add(Move.BoolFlip(0)) }

            sink.carryBinaryChannels(state, state.moveSink)
            state.apply(sink.toMove())

            val flipped = indicator xor (direct % 2 == 1)
            assertEquals(if (flipped) 1L else 0L, state.assignment.intValue(1))
            assertEquals(0L, state.cost)
        }
    }
}
