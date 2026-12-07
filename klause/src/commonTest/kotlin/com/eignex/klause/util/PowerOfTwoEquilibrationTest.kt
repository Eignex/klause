package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertEquals

class PowerOfTwoEquilibrationTest {
    @Test
    fun `a row exponent should round the binary logarithm up from the square root of two`() {
        val magnitudes = mapOf(
            1.4142135623730949 to 0,
            1.4142135623730951 to -1,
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
