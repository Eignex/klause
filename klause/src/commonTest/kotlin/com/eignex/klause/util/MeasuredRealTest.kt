package com.eignex.klause.util

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MeasuredRealTest {

    @Test
    fun `a sum should keep a term that cancellation exposes`() {
        val sum = MeasuredReal.exact(1e16) + MeasuredReal.exact(1.0) - MeasuredReal.exact(1e16)

        assertEquals(1.0, sum.value)
        assertEquals(0.0, sum.error)
    }

    @Test
    fun `a product should keep the digits a double drops`() {
        val factor = 1.0 + 1.0 / (1L shl 30)
        val product = MeasuredReal.exact(factor) * MeasuredReal.exact(factor)

        val exact = checkNotNull(BigFraction.ofDouble(factor)).let { it * it }
        assertEquals(exact, product.fraction())
        assertEquals(0.0, product.error)
    }

    @Test
    fun `a decimal source number should be read within its reported error`() {
        val tenth = BigFraction.of(1L, 10L)
        val measured = MeasuredReal.of(tenth)

        val read = checkNotNull(BigFraction.ofDouble(measured.hi)) + checkNotNull(BigFraction.ofDouble(measured.lo))
        val miss = read - tenth
        val distance = if (miss.signum() < 0) miss.negated() else miss
        assertTrue(distance <= checkNotNull(BigFraction.ofDouble(measured.error)))
        assertTrue(measured.error < 1e-30)
    }

    @Test
    fun `quotients and roots of representable results should be exact`() {
        assertEquals(0.25, MeasuredReal.exact(4.0).reciprocal().value)
        assertEquals(0.0, MeasuredReal.exact(4.0).reciprocal().error)
        assertEquals(3.0, MeasuredReal.exact(9.0).squareRoot().value)
        assertEquals(0.0, MeasuredReal.exact(9.0).squareRoot().error)
    }

    @Test
    fun `a corrected root should square back within its error`() {
        val root = MeasuredReal.exact(2.0).squareRoot()

        val miss = root * root - MeasuredReal.exact(2.0)

        assertTrue(miss.magnitude().value <= miss.error)
        assertTrue(root.error < 1e-29)
    }

    @Test
    fun `a value within its error of zero should leave the sign open`() {
        val value = MeasuredReal.within(-1e-9, 2e-9)

        assertNull(value.sign())
        assertFalse(value.isAtMostZero())
    }

    @Test
    fun `an overflow should decide no comparison`() {
        val overflow = MeasuredReal.exact(1e300) * MeasuredReal.exact(1e300)

        assertFalse(overflow.isDecided)
        assertNull(overflow.sign())
        assertFalse(overflow.isAtMostZero())
    }
}
