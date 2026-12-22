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
    fun `a changed occurrence count reorders equations whose terms are unchanged`() {
        val index = PolynomialPivotIndex(2, 4, PolynomialArithmetic())
        val first = linear(0 to 1L, 1 to 1L)
        val second = linear(2 to 1L, 3 to 1L)
        index.put(0, first)
        index.put(1, second)
        for (variable in 0..3) index.changeOccurrences(variable, if (variable < 2) 2 else 3)
        assertEquals(first, index.nextSection()?.equation)

        for (variable in 0..1) index.changeOccurrences(variable, 2)
        assertEquals(second, index.nextSection()?.equation)

        index.changeOccurrences(0, -3)
        val section = index.nextSection()

        assertEquals(first, section?.equation)
        assertEquals(0, section?.variable)
    }

    @Test
    fun `equal scores follow the order in which equations became pivotable`() {
        val index = PolynomialPivotIndex(2, 1, PolynomialArithmetic())
        val first = linear(0 to 1L, constant = 1)
        val second = linear(0 to 1L, constant = 2)
        index.put(0, first)
        index.put(1, second)
        assertEquals(first, index.nextSection()?.equation)

        index.put(0, Polynomial.of(listOf(PolynomialTerm(Monomial.of(mapOf(0 to 2)), BigFraction.ONE))))
        assertEquals(second, index.nextSection()?.equation)
        index.put(0, first)

        assertEquals(second, index.nextSection()?.equation)
    }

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
