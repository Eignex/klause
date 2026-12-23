package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull

class AlgebraicIntegersTest {
    private val arithmetic = AlgebraicArithmetic()

    @Test
    fun `irrational ceilings should use exact signed root order`() {
        val values = arithmetic.roots(RationalPolynomial.of(-2, 0, 1))
        for ((value, expected) in values.zip(listOf(bigIntOf(-1), bigIntOf(2)))) {
            val ceiling = arithmetic.ceilInteger(value)

            assertEquals(expected, ceiling)
        }
    }

    @Test
    fun `wide rational ceiling should preserve every integer bit`() {
        val value = arithmetic.rational(BigFraction.of(parseBigInt("18014398509481987"), bigIntOf(2)))

        val ceiling = arithmetic.ceilInteger(value)

        assertEquals(parseBigInt("9007199254740994"), ceiling)
    }

    @Test
    fun `integer root should remain integral with a nonpoint isolating interval`() {
        val value = AlgebraicReal(
            RationalPolynomial.of(-9, 0, 1),
            2,
            RationalInterval(BigFraction.ofLong(2), BigFraction.ofLong(4)),
        )

        val integer = arithmetic.exactInteger(value)

        assertEquals(bigIntOf(3), integer)
    }

    @Test
    fun `wide integer algebraic boundary should have an exact ceiling from either sign`() {
        val magnitude = parseBigInt("100000000000000000000")
        for (endpoint in listOf(magnitude, -magnitude)) {
            val value = AlgebraicReal(
                RationalPolynomial(listOf(BigFraction.of(-endpoint, BIG_ONE), BigFraction.ONE)),
                1,
                RationalInterval(
                    BigFraction.of(endpoint - BIG_ONE, BIG_ONE),
                    BigFraction.of(endpoint + BIG_ONE, BIG_ONE),
                ),
            )

            val ceiling = arithmetic.ceilInteger(value)

            assertEquals(endpoint, ceiling)
        }
    }

    @Test
    fun `irrational root should have no exact integer value`() {
        val value = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()

        val integer = arithmetic.exactInteger(value)

        assertNull(integer)
    }

    @Test
    fun `fractional roots should be recovered from nonpoint isolating intervals`() {
        val values = arithmetic.roots(RationalPolynomial.of(-1, -1, 6))

        val rationals = values.map { arithmetic.exactRational(it) }

        assertEquals(listOf(null, null), values.map { it.rational })
        assertEquals(listOf(BigFraction.of(bigIntOf(-1), bigIntOf(3)), BigFraction.of(bigIntOf(1), bigIntOf(2))),
            rationals)
    }

    @Test
    fun `a rational root should not be reported for an irrational root of the same polynomial`() {
        val values = arithmetic.roots(RationalPolynomial.of(2, -2, -1, 1))

        val rationals = values.map { arithmetic.exactRational(it) }

        assertEquals(listOf(null, BigFraction.ONE, null), rationals)
    }

    @Test
    fun `cancelled integer extraction should publish no result`() {
        val value = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val cancelled = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { true }))

        assertFailsWith<PolynomialInterrupted> { cancelled.exactInteger(value) }
    }
}
