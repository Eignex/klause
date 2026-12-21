package com.eignex.klause.factor.table

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.propagation.bake
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class RegularInvariantTest {

    // Accepts words ending in 2.
    private val transitions = longArrayOf(1, 2, 1, 2)

    private fun endsWith2Factor(n: Int): Factor = Regular(
        seq = IntArray(n) { it },
        numStates = 2,
        alphabetSize = 2,
        transitions = transitions,
        q0 = 1,
        accepting = intArrayOf(2),
    )

    @Test
    fun `reinitialization should forget accepting paths from the previous assignment`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 2) }, arrayOf(endsWith2Factor(2)))
        val state = LocalSearchState(problem.bake(), Random(7))
        state.assignment.setInt(0, 1)
        state.assignment.setInt(1, 2)
        state.recompute()

        state.assignment.setInt(1, 1)
        state.recompute()

        assertEquals(1L, state.cost)
        assertEquals(0, state.factors[0].deltaIfIntSet(state, 0, 0, 2))
        assertEquals(-1, state.factors[0].deltaIfIntSet(state, 0, 1, 2))
    }

    @Test
    fun `incremental degree and delta should match a full recompute over a stream of moves`() {
        val n = 5
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(1, 2) },
            factors = arrayOf<Factor>(endsWith2Factor(n)),
        )
        val state = LocalSearchState(problem.bake(), Random(7))
        for (i in 0 until n) state.assignment.setInt(i, 1)
        state.recompute()
        val rng = Random(99)
        repeat(16) { step ->
            val v = rng.nextInt(n)
            val nv = 1L + rng.nextInt(2)
            val before = state.factors[0].violationDegree(state, 0)
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, nv)
            state.apply(Move.IntSet(v, nv))
            val after = state.factors[0].violationDegree(state, 0)
            assertEquals(after - before, predicted, "step $step")
            val fresh = LocalSearchState(problem.bake(), Random(0))
            for (k in 0 until n) fresh.assignment.setInt(k, state.assignment.intValue(k))
            fresh.recompute()
            assertEquals(
                fresh.factors[0].violationDegree(fresh, 0),
                state.factors[0].violationDegree(state, 0),
                "step $step",
            )
        }
    }
}
