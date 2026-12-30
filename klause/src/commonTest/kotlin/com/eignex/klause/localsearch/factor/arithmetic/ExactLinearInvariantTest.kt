package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ExactLinearInvariantTest {

    @Test
    fun `direct integer update should score the reverse move from the repaired row`() {
        val domain = IntDomain(0L, 1L shl 61)
        val problem = intProblem(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            domain, domain,
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(1, 0)
        val row = assertIs<ExactLinearInvariant>(state.factors[0])

        state.assignment.setInt(0, 0)
        row.applyIntSet(state, 0, 0, 1)

        assertEquals(1, row.deltaIfIntSet(state, 0, 0, 1))
    }

    @Test
    fun `direct integer update should score the guard flip from the violated row`() {
        val guard = Lit.make(0, positive = true)
        val factor = Linear.implied(guard, longArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val problem = intProblem(arrayOf(IntDomain(0L, 1L shl 61)), factor, numBoolVars = 1)
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(0, bools = booleanArrayOf(true))
        val row = assertIs<ExactLinearInvariant>(state.factors[0])

        state.assignment.setInt(0, 1)
        row.applyIntSet(state, 0, 0, 0)

        assertEquals(-1, row.deltaIfBoolFlipped(state, 0, 0))
    }

    @Test
    fun `direct Boolean term flip should score the reverse flip from the updated sum`() {
        val factor = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofIntVar(0)),
            listOf(BigFraction.ONE, BigFraction.ONE), LinearOp.LE, BigFraction.ONE,
        )
        val problem = intProblem(arrayOf(IntDomain(0, 1)), factor, numBoolVars = 1)
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(1, bools = booleanArrayOf(false))
        val row = assertIs<ExactLinearInvariant>(state.factors[0])

        state.assignment.setBool(0, true)
        row.applyBoolFlip(state, 0, 0)

        assertEquals(-1, row.deltaIfBoolFlipped(state, 0, 0))
    }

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
