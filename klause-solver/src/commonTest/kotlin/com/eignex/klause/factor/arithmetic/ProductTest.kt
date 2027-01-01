package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.intProblem
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.recordingState
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ProductTest {
    @Test
    fun `fixed minimum operands should preserve aliased result solutions during reduction`() {
        for (product in listOf(Product(0, 1, 0), Product(1, 0, 0))) {
            val domains = arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(-1, 1))
            val reduction = assertIs<FactorReduction.Rewrite>(product.structuralReduce(domains))
            val row = assertNotNull(reduction.replacement.single().linearForm).rows.single()
            val constants = row.constants as IntegralConstants
            for (operand in -1L..1L) {
                val values = longArrayOf(Long.MIN_VALUE, operand)
                var activity = BIG_ZERO
                for (term in 0 until row.size) {
                    activity += constants.exactCoeff(term) * bigIntOf(values[Term.intVar(row.ref(term))])
                }

                assertEquals(operand == 1L, activity == constants.exactBound, "$product $operand")
            }
        }
    }

    @Test
    fun `wide fixed product reduction should retain aliased roles after remapping`() {
        val product = Product(0, 1, 2)
        val domains = arrayOf(
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE),
            IntDomain(-1, 1),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
        )
        val reduction = assertIs<FactorReduction.Rewrite>(product.structuralReduce(domains))
        val mapped = reduction.replacement.single().remap(VarRemap(intArrayOf(), intArrayOf(0, 1, 1)))
        val row = assertNotNull(mapped.linearForm).rows.single()
        val constants = row.constants as IntegralConstants
        for (value in -1L..1L) {
            var activity = BIG_ZERO
            for (term in 0 until row.size) {
                activity += constants.exactCoeff(term) * bigIntOf(value)
            }

            val sourceResidual = bigIntOf(value) - bigIntOf(Long.MIN_VALUE) * bigIntOf(value)
            assertEquals(sourceResidual, activity)
        }
    }

    @Test
    fun `Product deductions should be implied by their reasons under holes`() {
        val problem = intProblem(
            Product(a = 0, b = 1, result = 2),
            IntDomain(-2, 2), IntDomain(-2, 2), IntDomain(-4, 4),
        )
        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "product-deduction") { state ->
            state.tightenIntMin(0, 1L) && state.tightenIntMin(1, 1L) &&
                state.excludeIntValue(2, 1L) && state.tightenIntMax(2, 3L)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "product-conflict") { state ->
            state.tightenIntMin(0, 2L) && state.tightenIntMin(1, 2L) && state.tightenIntMax(2, 3L)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `reverse division by fixed minus one should keep satisfiable bounds at Long min value`() {
        val problem = intProblem(
            Product(a = 0, b = 1, result = 2),
            IntDomain(-2L, -1L),
            IntDomain(Long.MAX_VALUE, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE + 1L),
        )
        val state = recordingState(problem)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(IntDomain(-1L, -1L), state.intDomains[0])
        assertEquals(IntDomain(Long.MAX_VALUE, Long.MAX_VALUE), state.intDomains[1])
    }

    @Test
    fun `reverse division by fixed minus one should conflict when result is Long min value`() {
        val problem = intProblem(
            Product(a = 0, b = 1, result = 2),
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(-1L, -1L),
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE),
        )
        val state = recordingState(problem)
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `reverse division over negative divisor range should not overflow at Long min value`() {
        for ((resultDomain, expectedA) in listOf(
            IntDomain(Long.MIN_VALUE, -1L) to IntDomain(1L, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE) to IntDomain(1L shl 62, Long.MAX_VALUE),
        )) {
            val problem = intProblem(
                Product(a = 0, b = 1, result = 2),
                IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
                IntDomain(-2L, -1L),
                resultDomain,
            )
            val state = recordingState(problem)
            state.currentFactor = 0

            assertTrue(state.factorAt(0).propagate(state, 0), "$resultDomain")
            assertEquals(expectedA, state.intDomains[0], "$resultDomain")
        }
    }

    @Test
    fun `a square should move an operand bound that lies between its two roots`() {
        val problem = intProblem(Product(a = 0, b = 0, result = 1), IntDomain(-2L, 9L), IntDomain(10L, 50L))
        val state = recordingState(problem)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(4L, 7L), state.intDomains[0])
    }
}
