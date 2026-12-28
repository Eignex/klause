package com.eignex.klause.util

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ErrorFreeArithmeticTest {
    @Test
    fun `a sum and its tail should add up to the exact sum`() {
        val a = 1e16
        val b = 3.3

        val sum = a + b

        assertEquals(exact(a) + exact(b), exact(sum) + exact(sumTail(a, b, sum)))
        assertFalse(isExactSum(a, b, sum))
        assertTrue(isExactSum(a, 2.0, a + 2.0))
    }

    @Test
    fun `a product and its tail should add up to the exact product down to the smallest admitted magnitude`() {
        for ((a, b) in listOf(0.1 to 3.7, 1.0000000000000002e-146 to 4.1e-146)) {
            val product = a * b

            assertEquals(exact(a) * exact(b), exact(product) + exact(productTail(a, b, product)))
            assertFalse(isExactProduct(a, b, product))
        }
    }

    @Test
    fun `a product whose tail binary64 cannot hold should not count as exact`() {
        assertFalse(isExactProduct(3e-160, 5e-160, 3e-160 * 5e-160))
        assertFalse(isExactProduct(1e200, 1e200, 1e200 * 1e200))
        assertTrue(isExactProduct(0.0, 1e300, 0.0))
    }

    private fun exact(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))
}
