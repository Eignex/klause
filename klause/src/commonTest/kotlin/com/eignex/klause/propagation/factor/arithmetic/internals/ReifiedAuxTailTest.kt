package com.eignex.klause.propagation.factor.arithmetic.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ReifiedAuxTailTest {
    @Test
    fun `a newly settled indicator should retain its implication reason`() {
        for (value in listOf(false, true)) {
            val state = PropagationState(Problem(2, 0, emptyArray(), emptyList()), Assumptions.None)
            assertTrue(state.pinBool(1, true))
            val premise = Lit.make(1, false)

            val result = state.reifiedAuxTail(
                0,
                alwaysHolds = value,
                neverHolds = !value,
                pinAntecedent = { intArrayOf(premise) },
                propagateTrue = { error("settled body needs no propagation") },
                propagateFalse = { error("settled body needs no propagation") },
            )

            assertTrue(result)
            assertEquals(value, state.boolValues[0])
            assertEquals(listOf(premise), state.booleanReasons.antecedentsAt(0)?.toList())
        }
    }
}
