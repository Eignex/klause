package com.eignex.klause.lowering

import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class WideIntDigitsTest {
    private fun big(s: String) = parseBigInt(s)

    @Test
    fun `digits should split a value past Long and cover its magnitude`() {
        val v = big("55340232251193425925") // 5 + 7 * 2^32 + 3 * 2^64
        val w = 32
        val n = WideIntDigits.digitCount(v, w)
        assertEquals(listOf(5L, 7L, 3L), WideIntDigits.digitsOf(v, w, n).toList())
    }

    @Test
    fun `the width should keep a coefficient times a digit bound inside Long`() {
        // The rule that preserves refutation: max|coeff| * 2^width must not overflow.
        val limit = bigIntOf(Long.MAX_VALUE)
        for (c in listOf("1", "4096", "1000003", "1073741824")) {
            val coeff = big(c)
            val w = WideIntDigits.widthFor(coeff)
            assertTrue(coeff * WideIntDigits.pow2(w) <= limit, "coeff $c at width $w overflows Long")
        }
    }
}
