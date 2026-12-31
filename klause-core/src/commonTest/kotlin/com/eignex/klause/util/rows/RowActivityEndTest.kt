package com.eignex.klause.util.rows

import com.eignex.klause.util.numeric.termDown
import com.eignex.klause.util.numeric.termUp
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class RowActivityEndTest {
    @Test
    fun `an end that binary64 holds should be met exactly`() {
        val end = RowActivityEnd(greatest = true, 3)

        listOf(1.0, 2.0, 0.5).forEachIndexed(end::add)

        assertEquals(3.5, end.value)
        assertEquals(1.5, end.without(1))
    }

    @Test
    fun `rounded ends should enclose the exact activity and every remainder`() {
        val terms = listOf(0.1, 1e16, -3.3, 0.7)
        val exact = terms.map { assertNotNull(BigFraction.ofDouble(it)) }
        val activity = exact.reduce { a, b -> a + b }
        val least = RowActivityEnd(greatest = false, terms.size)
        val greatest = RowActivityEnd(greatest = true, terms.size)

        terms.forEachIndexed(least::add)
        terms.forEachIndexed(greatest::add)

        assertTrue(assertNotNull(BigFraction.ofDouble(least.value)) < activity)
        assertTrue(assertNotNull(BigFraction.ofDouble(greatest.value)) > activity)
        for (k in terms.indices) {
            val rest = activity - exact[k]
            assertTrue(assertNotNull(BigFraction.ofDouble(least.without(k))) <= rest)
            assertTrue(assertNotNull(BigFraction.ofDouble(greatest.without(k))) >= rest)
        }
    }

    @Test
    fun `a term that absorbs the others should leave them their own sum`() {
        val end = RowActivityEnd(greatest = false, 3)

        listOf(-1e18, -100.0, 1.0).forEachIndexed(end::add)

        assertEquals(-99.0, end.without(0))
    }

    @Test
    fun `an infinite term should leave a finite remainder only for itself`() {
        val end = RowActivityEnd(greatest = false, 3)

        listOf(2.0, Double.NEGATIVE_INFINITY, 3.0).forEachIndexed(end::add)

        assertEquals(Double.NEGATIVE_INFINITY, end.value)
        assertEquals(1..1, end.tightenable)
        assertEquals(5.0, end.without(1))
        assertEquals(Double.NEGATIVE_INFINITY, end.without(0))
    }

    @Test
    fun `a term that underflows should still enclose the exact product`() {
        val tiny = Double.MIN_VALUE
        val product = assertNotNull(BigFraction.ofDouble(1.5)) * assertNotNull(BigFraction.ofDouble(tiny))

        assertTrue(assertNotNull(BigFraction.ofDouble(termDown(1.5, tiny))) < product)
        assertTrue(assertNotNull(BigFraction.ofDouble(termUp(1.5, tiny))) > product)
    }
}
