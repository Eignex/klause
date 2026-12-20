package com.eignex.klause.localsearch.movesource

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PairSwapTest {

    private fun problem(): Problem = Problem(
        numBoolVars = 0,
        numIntVars = 4,
        intDomains = Array(4) { IntDomain(0, 5) },
        factors = arrayOf<Factor>(Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.LE, 99)),
    )

    private fun prepared(seed: Long): LocalSearchState {
        val state = LocalSearchState(problem().bake(), Random(seed))
        state.shaping.objective = LinearObjective(intCoefficients = longArrayOf(0, 1, 0, 1))
        // Distinct values so int swaps are always legal.
        state.assignment.setInt(0, 2)
        state.assignment.setInt(1, 4)
        state.assignment.setInt(2, 1)
        state.assignment.setInt(3, 3)
        state.recompute()
        return state
    }

    @Test
    fun `objective hot-spot var should be -1 when the objective exposes no int gradient`() {
        val state = LocalSearchState(problem().bake(), Random(1))
        assertEquals(-1, state.shaping.objectiveHotSpotIntVar(state.rng))
    }

    @Test
    fun `pair swaps should exchange distinct int values`() {
        val state = prepared(7)
        val sink = MoveSink()
        var swaps = 0
        repeat(10) {
            sink.clear()
            PairSwap(cap = 8).generate(state, sink)
            for (m in sink.list) {
                m as Move.Compound
                assertEquals(2, m.parts.size)
                val first = m.parts[0] as Move.IntSet
                val second = m.parts[1] as Move.IntSet
                assertEquals(state.assignment.intValue(second.varId), first.newValue)
                assertEquals(state.assignment.intValue(first.varId), second.newValue)
                swaps++
            }
        }
        assertTrue(swaps > 0, "the fixture must produce int swaps")
    }
}
