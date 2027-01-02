package com.eignex.klause.util.numeric

import com.eignex.klause.util.powerOfTwo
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
    fun `a finite sum near the binary64 limit should keep its exact tail in either operand order`() {
        val ulpHalf = powerOfTwo(970)
        val cases = listOf(
            3.0 * ulpHalf to -Double.MAX_VALUE,
            -3.0 * ulpHalf to Double.MAX_VALUE,
            7.0 * ulpHalf to -Double.MAX_VALUE,
            (powerOfTwo(1022) + 3.0 * ulpHalf) to -Double.MAX_VALUE,
        )
        for ((a, b) in cases) {
            val sum = a + b
            val tail = sumTail(a, b, sum)
            val swappedTail = sumTail(b, a, sum)

            assertEquals(swappedTail, tail)
            assertEquals(exact(a) + exact(b), exact(sum) + exact(tail))
            assertFalse(isExactSum(a, b, sum))
            assertEquals(sumDown(b, a), sumDown(a, b))
            assertEquals(sumUp(b, a), sumUp(a, b))
        }
    }

    @Test
    fun `an overflowing sum should return a NaN tail`() {
        for ((a, b) in listOf(
            Double.MAX_VALUE to Double.MAX_VALUE,
            -Double.MAX_VALUE to -Double.MAX_VALUE,
        )) {
            assertTrue(sumTail(a, b, a + b).isNaN())
        }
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

    private class ProductCase(val a: Double, val b: Double, val c: Double, val d: Double, val expected: Boolean)

    @Test
    fun `exactProductEquals should compare finite cross products without overflow or underflow`() {
        val cases = listOf(
            ProductCase(-0.875, 6.0, -1.75, 3.0, true),
            ProductCase(-0.875, 6.0, -1.7500000000000002, 3.0, false),
            ProductCase(Double.MAX_VALUE, 0.5, Double.MAX_VALUE / 2.0, 1.0, true),
            ProductCase(Double.MIN_VALUE, 2.0, Double.MIN_VALUE * 2.0, 1.0, true),
            ProductCase(-1.0, 2.0, 1.0, 2.0, false),
            ProductCase(0.0, Double.MAX_VALUE, 1.0, 0.0, true),
        )
        for (case in cases) {
            assertEquals(
                case.expected,
                exactProductEquals(case.a, case.b, case.c, case.d),
                "${case.a} * ${case.b} == ${case.c} * ${case.d}",
            )
        }
    }

    @Test
    fun `exactProductEquals should reject non-finite operands`() {
        assertFalse(exactProductEquals(Double.POSITIVE_INFINITY, 1.0, Double.POSITIVE_INFINITY, 1.0))
    }

    private fun exact(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))
}
