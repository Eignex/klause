package com.eignex.klause.util

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RowActivityEndTest {
    @Test
    fun `an end that binary64 holds should be met exactly`() {
        val end = endOf(greatest = true, 1.0, 2.0, 0.5)

        assertEquals(3.5, end.value)
        assertEquals(1.5, end.without(1))
    }

    @Test
    fun `rounded ends should enclose the exact activity and every remainder`() {
        val terms = doubleArrayOf(0.1, 1e16, -3.3, 0.7)
        val least = endOf(greatest = false, *terms)
        val greatest = endOf(greatest = true, *terms)
        val activity = terms.map(::exact).reduce { a, b -> a + b }

        assertTrue(exact(least.value) < activity && activity < exact(greatest.value))
        for (k in terms.indices) {
            val rest = activity - exact(terms[k])
            assertTrue(exact(least.without(k)) <= rest && rest <= exact(greatest.without(k)))
        }
    }

    @Test
    fun `a term that absorbs the others should leave them their own sum`() {
        val end = endOf(greatest = false, -1e18, -100.0, 1.0)

        assertEquals(-99.0, end.without(0))
    }

    @Test
    fun `an infinite term should leave a finite remainder only for itself`() {
        val end = endOf(greatest = false, 2.0, Double.NEGATIVE_INFINITY, 3.0)

        assertEquals(Double.NEGATIVE_INFINITY, end.value)
        assertEquals(1..1, end.tightenable)
        assertEquals(5.0, end.without(1))
        assertEquals(Double.NEGATIVE_INFINITY, end.without(0))
    }

    @Test
    fun `a term that underflows should still enclose the exact product`() {
        val tiny = Double.MIN_VALUE
        val product = exact(1.5) * exact(tiny)

        assertTrue(exact(termDown(1.5, tiny)) < product && product < exact(termUp(1.5, tiny)))
    }

    private fun endOf(greatest: Boolean, vararg terms: Double): RowActivityEnd {
        val end = RowActivityEnd(greatest, terms.size)
        for (k in terms.indices) end.add(k, terms[k])
        return end
    }

    private fun exact(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))
}
