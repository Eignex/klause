package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AbsInvariantTest {
    @Test
    fun `aliased move deltas should agree with complete source grading`() {
        for (result in listOf(0, 1)) {
            val source = Problem(0, 2, Array(2) { IntDomain(-4, 4) }, arrayOf(Abs(0, result)))
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            for (old in -3L..3L) {
                for (target in -3L..3L) {
                    state.assignAndRecompute(old, 2L)
                    val before = state.cost
                    val predicted = state.netDelta(Move.IntSet(0, target))
                    state.assignment.setInt(0, target)
                    state.recompute()

                    assertEquals(state.cost - before, predicted)
                }
            }
        }
    }

    @Test
    fun `repairs should respect domain holes and reduce the aliased residual`() {
        for (result in listOf(0, 1)) {
            val source = Problem(0, 2, Array(2) { IntDomain(-4, 4).excludeValue(2) }, arrayOf(Abs(0, result)))
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            state.assignAndRecompute(-3L, 4L)

            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

            assertTrue(state.moveSink.list.isNotEmpty())
            for (move in state.moveSink.list) {
                val candidate = move as Move.IntSet
                assertTrue(candidate.newValue in state.rootDomains[candidate.varId])
                assertTrue(state.netDelta(candidate) <= 0L)
            }
        }
    }

    @Test
    fun `minimum signed operand should never receive a zero violation`() {
        val source = Problem(0, 2, Array(2) { IntDomain(Long.MIN_VALUE, Long.MAX_VALUE) }, arrayOf(Abs(0, 1)))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignAndRecompute(Long.MIN_VALUE, Long.MIN_VALUE)

        assertTrue(state.factors[0].isViolated(state, 0))
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `int max soft cap should keep large residual positive during recompute`() {
        val source = Problem(
            0,
            2,
            arrayOf(IntDomain(0L, 2_147_483_648L), IntDomain(0L, 0L)),
            arrayOf(Abs(0, 1)),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.violationSoftCap = Int.MAX_VALUE
        state.assignAndRecompute(2_147_483_648L, 0L)

        assertEquals(Int.MAX_VALUE, state.factors[0].violationDegree(state, 0))
        assertEquals(Int.MAX_VALUE.toLong(), state.cost)
        assertEquals(1, state.violated.size)
    }
}
