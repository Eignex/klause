package com.eignex.klause.util.rows

import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.magnitudeBitLength
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class IntegralRowScalingTest {
    @Test
    fun `the common denominator and divisor should give primitive integer coefficients`() {
        val values = listOf(
            BigFraction.of(bigIntOf(2), bigIntOf(3)),
            BigFraction.of(bigIntOf(-4), bigIntOf(9)),
            BigFraction.ZERO,
        )

        val denominator = assertNotNull(commonRowDenominator(values))
        val divisor = rowDivisor(values, coefficient = { it.scaledRowCoefficient(denominator) })

        assertEquals(BigFraction.of(bigIntOf(9), bigIntOf(2)), BigFraction.of(denominator, divisor))
    }

    @Test
    fun `a common denominator beyond the caller allowance should be declined`() {
        val values = listOf(BigFraction.ofLong(3).reciprocal(), BigFraction.ofLong(5).reciprocal())

        val denominator = commonRowDenominator(values, accept = { it.magnitudeBitLength() <= 3 })

        assertNull(denominator)
    }
}
