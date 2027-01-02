package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.assertRealSetGrades
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.realProblem
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertTrue

class RealAbsInvariantTest {
    @Test
    fun `real absolute value deltas should replace every aliased source role`() {
        for (result in listOf(0, 1)) {
            val source = realProblem(
                Abs.real(0, result),
                realLower = doubleArrayOf(-4.0, -4.0),
                realUpper = doubleArrayOf(4.0, 4.0),
            )
            val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
            for (old in listOf(-3.0, 0.0, 3.0)) {
                for (target in listOf(-2.0, 0.0, 2.0)) {
                    state.assignment.setReal(0, old)
                    state.assignment.setReal(1, 2.0)
                    state.recompute()
                    state.assertRealSetGrades(target)
                }
            }
        }
    }

    @Test
    fun `non finite real abs should remain violated when soft cap is zero`() {
        val source = realProblem(
            Abs.real(0, 1),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.violationSoftCap = 0
        state.assignment.setReal(0, Double.POSITIVE_INFINITY)
        state.assignment.setReal(1, 0.0)

        state.recompute()

        assertTrue(state.factors[0].isViolated(state, 0))
        assertTrue(state.cost > 0L)
    }
}
