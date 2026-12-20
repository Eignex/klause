package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import kotlin.test.Test
import kotlin.test.assertEquals

class ReifiedPseudoBooleanPropagatorTest {

    @Test
    fun `reified pseudo-boolean deductions should be implied by their reasons with the indicator on variable zero`() {
        val weights = longArrayOf(2L, 3L, 1L, 2L)
        val literals = intArrayOf(Lit.make(1, true), Lit.make(2, false), Lit.make(3, true), Lit.make(4, false))
        for (op in PbOp.entries) {
            val problem = Problem(5, 0, emptyArray(), listOf(ReifiedPseudoBoolean(0, weights, literals, op, 4L)))
            val ded = if (op == PbOp.GE) listOf(1 to false, 4 to true) else listOf(2 to false)
            val con = if (op == PbOp.GE) listOf(1 to false, 2 to true) else listOf(1 to true, 2 to false)
            for ((expected, pins) in listOf(Outcome.DEDUCTION to ded, Outcome.CONFLICT to con)) {
                val res = PropagationReasonOracle.assertReasonsImply(problem, "reified-pb-$op-$expected") { state ->
                    state.pinBool(0, true) && pins.all { (v, b) -> state.pinBool(v, b) }
                }
                assertEquals(expected, res, "$op $expected")
            }
        }
    }
}
