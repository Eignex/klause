package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class PolynomialPivotIndexTest {
    @Test
    fun `replaced and removed equations leave no earlier pivot behind`() {
        val index = PolynomialPivotIndex(1, 2, PolynomialArithmetic())
        index.put(0, linear(0 to 1L, constant = 1))
        assertEquals(0, index.nextSection()?.variable)

        index.put(0, linear(1 to 3L, constant = 1))
        assertEquals(1, index.nextSection()?.variable)
        index.remove(0)

        assertNull(index.nextSection())
    }

    private fun linear(vararg terms: Pair<Int, Long>, constant: Long = 0): Polynomial = Polynomial.of(
        terms.map { (variable, coefficient) ->
            PolynomialTerm(Monomial.of(mapOf(variable to 1)), BigFraction.ofLong(coefficient))
        } + PolynomialTerm(Monomial.ONE, BigFraction.ofLong(constant)),
    )
}
