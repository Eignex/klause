package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.propagatorProjection
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ArrayMinMaxTest {
    @Test
    fun `a singleton extremum equated to itself should reduce to a tautology`() {
        for (max in listOf(false, true)) {
            val factor = ArrayMinMax(0, intArrayOf(0), max)

            val reduced = factor.structuralReduce(arrayOf(IntDomain(0, 2)))

            assertTrue(assertIs<FactorReduction.Rewrite>(reduced).replacement.isEmpty())
        }
    }

    @Test
    fun `ArrayMinMax deductions should be implied by their reasons under holes`() {
        for (max in listOf(false, true)) {
            val problem = Problem(0, 4, Array(4) { IntDomain(0, 3) }, listOf(ArrayMinMax(0, intArrayOf(1, 2, 3), max)))
            val ded = PropagationReasonOracle.assertReasonsImply(problem, "array-minmax-$max-ded") { state ->
                if (max) state.tightenIntMin(1, 2L) && state.excludeIntValue(0, 2L) && state.tightenIntMax(2, 1L)
                else state.tightenIntMax(1, 1L) && state.excludeIntValue(0, 1L) && state.tightenIntMin(2, 2L)
            }
            assertEquals(Outcome.DEDUCTION, ded, "max=$max deduction")
            val con = PropagationReasonOracle.assertReasonsImply(problem, "array-minmax-$max-con") { state ->
                if (max) state.tightenIntMin(1, 2L) && state.tightenIntMax(0, 1L)
                else state.tightenIntMax(1, 1L) && state.tightenIntMin(0, 2L)
            }
            assertEquals(Outcome.CONFLICT, con, "max=$max conflict")
        }
    }

    @Test
    fun `ArrayMinMax should subscribe only to bound events`() {
        val minMax = ArrayMinMax(result = 3, xs = intArrayOf(0, 1, 2), max = true)
        val watches = minMax.propagatorProjection().initialIntEventWatches!!
        val expected = (0 until 4).flatMap { listOf(it to IntEvent.LB_RAISED, it to IntEvent.UB_LOWERED) }.toSet()
        assertEquals(expected, watches.map { IntEvent.intVarOf(it) to IntEvent.kindOf(it) }.toSet())
    }
}
