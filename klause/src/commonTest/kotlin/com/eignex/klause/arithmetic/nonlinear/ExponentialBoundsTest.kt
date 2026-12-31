package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ExponentialBoundsTest {
    @Test
    fun `an outward exponential should enclose negative and positive arguments`() {
        val exact = TranscendentalArithmetic()
        for (argument in listOf(-2.0, 0.125, 3.0)) {
            val point = requireNotNull(BigFraction.ofDouble(argument))
            val expected = exact.exp(RationalEnclosure.point(point), 18)

            val actual = numericalExponential(argument)

            assertTrue(requireNotNull(BigFraction.ofDouble(actual.lower)) <= expected.lower)
            assertTrue(requireNotNull(BigFraction.ofDouble(actual.upper)) >= expected.upper)
        }
    }

    @Test
    fun `an exponential below the representable range should keep an upper bound`() {
        assertEquals(ExponentialBounds(0.0, Double.MIN_VALUE), numericalExponential(-1100.0))
    }
}
