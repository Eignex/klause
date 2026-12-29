package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class PolynomialEquationalProjectionTest {
    private val arithmetic = PolynomialArithmetic()
    private val x = Polynomial.variable(0)
    private val y = Polynomial.variable(1)

    @Test
    fun `an equation defines its isolated linear coordinate as a section`() {
        val equation = arithmetic.subtract(x, arithmetic.power(y, 2))

        val section = assertNotNull(equationalSection(equation, arithmetic))

        assertEquals(0, section.variable)
        assertEquals(arithmetic.power(y, 2), section.replacement)
    }

    @Test
    fun `a variable coefficient cannot define a total equality section`() {
        val equation = arithmetic.subtract(arithmetic.multiply(x, y), Polynomial.ONE)

        assertNull(equationalSection(equation, arithmetic))
    }
}
