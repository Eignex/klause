package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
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

class ExactLinearInvariantTest {

    @Test
    fun `a sum driven past 128 bits and back should keep its cost and deltas exact`() {
        val n = 8
        val far = 1L shl 62
        val row = Linear(LongArray(n) { Long.MAX_VALUE }, IntArray(n) { it }, LinearOp.LE, 0L)
        val baked = Problem(0, n, Array(n) { IntDomain(-far, far) }, arrayOf<Factor>(row)).bake()
        val state = LocalSearchState(baked, Random(0))
        for (v in 0 until n) state.assignment.setInt(v, 0L)
        state.recompute()
        val path = List(n) { it to far } + List(n) { it to 0L }

        for ((v, value) in path) {
            val move = Move.IntSet(v, value)
            val predicted = state.netDelta(move)
            val before = state.cost
            state.apply(move)
            val fresh = LocalSearchState(baked, Random(0))
            for (u in 0 until n) fresh.assignment.setInt(u, state.assignment.intValue(u))
            fresh.recompute()

            assertEquals(fresh.cost, state.cost, "x$v = $value")
            assertEquals(predicted, state.cost - before, "x$v = $value")
        }
    }

    @Test
    fun `a residual one below the signed 128-bit minimum should grade as satisfied`() {
        val state = minimumActivityState()

        val degree = state.factors[0].violationDegree(state, 0)

        assertEquals(0, degree)
    }

    @Test
    fun `a satisfied residual one below the signed 128-bit minimum should propose no repair`() {
        val state = minimumActivityState()
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertTrue(sink.list.isEmpty())
    }

    // Four `Long.MIN_VALUE·2^62` terms sum to exactly `-2^127`, so `sum - 1` leaves the signed 128-bit range.
    private fun minimumActivityState(): LocalSearchState {
        val n = 4
        val far = 1L shl 62
        val row = Linear(LongArray(n) { Long.MIN_VALUE }, IntArray(n) { it }, LinearOp.LE, 1L)
        val baked = Problem(0, n, Array(n) { IntDomain(0L, far) }, arrayOf<Factor>(row)).bake()
        val state = LocalSearchState(baked, Random(0))
        for (v in 0 until n) state.assignment.setInt(v, 0L)
        state.recompute()
        assertIs<ExactLinearInvariant>(state.factors[0])
        for (v in 0 until n) state.apply(Move.IntSet(v, far))
        return state
    }
}
