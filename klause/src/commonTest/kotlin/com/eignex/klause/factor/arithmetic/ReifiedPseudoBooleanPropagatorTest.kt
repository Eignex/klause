package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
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
            val problem = Problem(
                numBoolVars = 5,
                numIntVars = 0,
                intDomains = emptyArray(),
                factors = arrayOf<Factor>(
                    ReifiedPseudoBoolean(
                        auxBoolVar = 0,
                        weights = weights,
                        literals = literals,
                        op = op,
                        bound = 4L,
                    ),
                ),
            )
            val deduction = PropagationReasonOracle.assertReasonsImply(problem, "reified-pb-$op-deduction") { state ->
                when (op) {
                    PbOp.LE, PbOp.EQ -> state.pinBool(0, true) && state.pinBool(2, false)
                    PbOp.GE -> state.pinBool(0, true) && state.pinBool(1, false) && state.pinBool(4, true)
                }
            }
            assertEquals(Outcome.DEDUCTION, deduction, "$op deduction")

            val conflict = PropagationReasonOracle.assertReasonsImply(problem, "reified-pb-$op-conflict") { state ->
                when (op) {
                    PbOp.LE, PbOp.EQ -> state.pinBool(0, true) && state.pinBool(1, true) && state.pinBool(2, false)
                    PbOp.GE -> state.pinBool(0, true) && state.pinBool(1, false) && state.pinBool(2, true)
                }
            }
            assertEquals(Outcome.CONFLICT, conflict, "$op conflict")
        }
    }
}
