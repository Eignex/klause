package com.eignex.klause.propagation

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.presolve.PresolveBudget
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class PropagationControlTest {
    @Test
    fun `a nested propagation allowance should retain the tighter quota`() {
        val budget = PresolveBudget(100L)
        val control = PropagationControl(budget.slice(80L), budget.slice(10L))
        val arithmetic = PolynomialArithmetic(control)

        assertFailsWith<PolynomialInterrupted> {
            arithmetic.execution.operation { repeat(20) { arithmetic.step() } }
        }

        assertEquals(10L, budget.spent())
    }
}
