package com.eignex.klause.util.numeric

import kotlin.test.Test
import kotlin.test.assertEquals

class PowerOfTwoEquilibrationTest {
    @Test
    fun `a row exponent should round the binary logarithm up from the square root of two`() {
        // ln(v) / ln(2) gives exactly 40.5 and -39.5 for the last two, which half-up rounding pushes the wrong way.
        val magnitudes = mapOf(
            1.4142135623730949 to 0,
            1.4142135623730951 to -1,
            1.4142135623730949 * TWO_TO_40 to -40,
            1.4142135623730949 / TWO_TO_40 to 40,
        )

        val exponents = magnitudes.mapValues { (magnitude, _) ->
            val rowExponents = IntArray(1)
            equilibrateByPowersOfTwo(1, 1, intArrayOf(0, 1), intArrayOf(0), doubleArrayOf(magnitude), rowExponents,
                IntArray(1), passes = 1)
            rowExponents.single()
        }

        assertEquals(magnitudes, exponents)
    }
}

private const val TWO_TO_40 = 1099511627776.0
