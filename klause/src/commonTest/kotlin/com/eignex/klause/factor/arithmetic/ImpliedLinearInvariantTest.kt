package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.bake
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ImpliedLinearInvariantTest {

    @Test
    fun `implied linear invariant should match recomputed cost and break make counts across moves`() {
        for (positive in listOf(true, false)) {
            for (op in listOf(LinearOp.LE, LinearOp.EQ, LinearOp.NE)) {
                val guard = Lit.make(0, positive)
                val row = Linear.implied(guard, longArrayOf(2L, -1L), intArrayOf(0, 1), op, 3L)
                val baked = Problem(1, 2, arrayOf(IntDomain(0L, 6L), IntDomain(0L, 6L)), arrayOf<Factor>(row)).bake()
                val state = LocalSearchState(baked, Random(0))
                assertIs<ImpliedLinearInvariant>(state.factors[0])
                state.assignment.setBool(0, false)
                state.assignment.setInt(0, 0L)
                state.assignment.setInt(1, 0L)
                state.recompute()

                val moves = listOf(
                    Move.BoolFlip(0),
                    Move.IntSet(0, 4L),
                    Move.IntSet(1, 5L),
                    Move.BoolFlip(0),
                    Move.IntSet(0, 2L),
                    Move.IntSet(1, 1L),
                    Move.BoolFlip(0),
                    Move.IntSet(0, 5L),
                )
                for (move in moves) {
                    val predicted = state.netDelta(move)
                    val before = state.cost
                    state.apply(move)

                    val fresh = LocalSearchState(baked, Random(0))
                    fresh.assignment.setBool(0, state.assignment.boolValue(0))
                    fresh.assignment.setInt(0, state.assignment.intValue(0))
                    fresh.assignment.setInt(1, state.assignment.intValue(1))
                    fresh.recompute()

                    assertEquals(fresh.cost, state.cost, "$op pos=$positive $move")
                    assertEquals(predicted, state.cost - before, "$op pos=$positive $move")
                    assertEquals(fresh.boolBreakCount[0], state.boolBreakCount[0], "break $op pos=$positive $move")
                    assertEquals(fresh.boolMakeCount[0], state.boolMakeCount[0], "make $op pos=$positive $move")
                }
            }
        }
    }

    @Test
    fun `violated implied invariant should propose guard flip and integer snap repairs`() {
        val guard = Lit.make(0, false)
        val row = Linear.implied(guard, longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 4L)
        val baked = Problem(1, 2, arrayOf(IntDomain(0L, 6L), IntDomain(0L, 6L)), arrayOf<Factor>(row)).bake()
        val state = LocalSearchState(baked, Random(0))
        state.assignment.setBool(0, false)
        state.assignment.setInt(0, 4L)
        state.assignment.setInt(1, 3L)
        state.recompute()

        val activeSink = MoveSink()
        state.factors[0].proposeRepairMoves(state, 0, activeSink)
        assertTrue(Move.BoolFlip(0) in activeSink.list)
        assertTrue(Move.IntSet(0, 1L) in activeSink.list)
        assertTrue(Move.IntSet(1, 0L) in activeSink.list)

        state.apply(Move.BoolFlip(0))
        val inactiveSink = MoveSink()
        state.factors[0].proposeRepairMoves(state, 0, inactiveSink)
        assertTrue(inactiveSink.list.isEmpty())
    }

    @Test
    fun `exact implied invariant should keep cost and deltas exact past 64 bits`() {
        val far = 1L shl 62
        val guard = Lit.make(0, false)
        val row = Linear.implied(guard, longArrayOf(Long.MAX_VALUE, Long.MAX_VALUE), intArrayOf(0, 1), LinearOp.LE, 0L)
        val baked = Problem(1, 2, arrayOf(IntDomain(-far, far), IntDomain(-far, far)), arrayOf<Factor>(row)).bake()
        val state = LocalSearchState(baked, Random(0))
        assertIs<ExactLinearInvariant>(state.factors[0])
        state.assignment.setBool(0, true)
        state.assignment.setInt(0, far)
        state.assignment.setInt(1, far)
        state.recompute()
        assertEquals(0L, state.cost)

        val flip = Move.BoolFlip(0)
        val predicted = state.netDelta(flip)
        state.apply(flip)
        assertTrue(state.cost > 0L)
        assertEquals(predicted, state.cost)

        val sink = MoveSink()
        state.factors[0].proposeRepairMoves(state, 0, sink)
        assertTrue(Move.BoolFlip(0) in sink.list)
    }
}
