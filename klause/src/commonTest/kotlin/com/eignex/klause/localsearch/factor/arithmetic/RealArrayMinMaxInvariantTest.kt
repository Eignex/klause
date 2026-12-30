package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class RealArrayMinMaxInvariantTest {
    @Test
    fun `real move deltas should preserve repeated operand and result aliases`() {
        for (max in listOf(false, true)) {
            val source = realProblem(
                ArrayMinMax.real(0, intArrayOf(0, 1, 0), max),
                realLower = doubleArrayOf(0.0, 0.0),
                realUpper = doubleArrayOf(4.0, 4.0),
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(0))
            state.assignment.setReal(0, if (max) 1.0 else 3.0)
            state.assignment.setReal(1, 2.0)
            state.recompute()
            val before = state.cost
            val proposed = if (max) 3.0 else 1.0
            var predicted = 0
            state.forEachRealFactorDelta(0, proposed) { _, delta -> predicted += delta }

            state.apply(Move.RealSet(0, proposed))

            assertEquals(predicted.toLong(), state.cost - before)
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `a leaf enforced extremum should stay inert in local search`() {
        val source = realProblem(
            ArrayMinMax.real(0, intArrayOf(1, 2), true).leafEnforcedCopy(),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(4.0, 4.0, 4.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(0))
        state.assignment.setReal(0, 0.0)
        state.assignment.setReal(1, 3.0)
        state.recompute()

        assertEquals(0L, state.cost)
    }
}
