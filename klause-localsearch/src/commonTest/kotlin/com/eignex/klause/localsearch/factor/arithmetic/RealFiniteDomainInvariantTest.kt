package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.assertRealSetGrades
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RealFiniteDomainInvariantTest {
    @Test
    fun `membership deltas should agree with full recompute and score zero on declared values`() {
        val members = doubleArrayOf(-2.5, 0.125, 3.0)
        val source = realProblem(
            RealFiniteDomain(0, members),
            realLower = doubleArrayOf(-10.0),
            realUpper = doubleArrayOf(10.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        for (member in members) {
            state.assignment.setReal(0, member)
            state.recompute()
            assertEquals(0L, state.cost)
        }
        state.assignment.setReal(0, 0.5)
        state.recompute()
        assertTrue(state.cost > 0L)
        state.assertRealSetGrades(0.125)
        state.assertRealSetGrades(1.5)
    }

    @Test
    fun `repairs and jumps should emit in bound declared members`() {
        val members = doubleArrayOf(-2.5, 0.125, 3.0, 9.0)
        val source = realProblem(
            RealFiniteDomain(0, members),
            realLower = doubleArrayOf(-1.0),
            realUpper = doubleArrayOf(5.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignment.setReal(0, 1.0)
        state.recompute()

        val repairSink = MoveSink()
        state.factors[0].proposeRepairMoves(state, 0, repairSink)
        assertTrue(Move.RealSet(0, 0.125) in repairSink.list)
        assertTrue(repairSink.list.all { state.netDelta(it) < 0L })

        val jumpSink = MoveSink()
        (state.factors[0] as RealFiniteDomainInvariant).proposeRealJumps(state, 0, 0, jumpSink)
        assertEquals(setOf(Move.RealSet(0, 0.125), Move.RealSet(0, 3.0)), jumpSink.list.toSet())
    }
}
