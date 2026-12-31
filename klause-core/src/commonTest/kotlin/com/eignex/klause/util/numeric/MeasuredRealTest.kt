package com.eignex.klause.util.numeric

import com.eignex.klause.util.powerOfTwo
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.exp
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
        val distance = miss.abs()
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
    fun `an exponential and its logarithm should carry the digits of a pair`() {
        for (argument in listOf(16.0, -300.0, 1e-9)) {
            val value = MeasuredReal.exact(argument).exponential()
            val miss = value.logarithm() - MeasuredReal.exact(argument)

            assertTrue(abs(value.value - exp(argument)) <= 4e-16 * value.value, "$argument")
            assertTrue(value.error <= 1e-27 * value.value, "$argument")
            assertTrue(miss.magnitude().value <= miss.error, "$argument")
        }
    }

    @Test
    fun `equal decimal sums should settle at zero`() {
        fun decimal(numerator: Long) = MeasuredReal.of(BigFraction.of(numerator, 10L))
        val difference = MeasuredReal.Sum().add(decimal(1)).add(decimal(2)).add(-decimal(3)).settled()

        assertEquals(0, difference.sign())
    }

    @Test
    fun `cancelling large terms should leave a hidden value undecided`() {
        fun decimal(numerator: Long) = MeasuredReal.of(BigFraction.of(numerator, 10L))
        val large = MeasuredReal.exact(1e100)
        val sum = MeasuredReal.Sum().add(MeasuredReal.ONE)
        for (numerator in listOf(1L, 2L, -3L)) sum.addProduct(decimal(numerator), large)

        assertNull(sum.settled().sign())
        assertTrue(sum.settled().squareRoot().upper >= 1.0)
    }

    @Test
    fun `the root of a residue should enclose zero within its error`() {
        val root = MeasuredReal.within(-1e-34, 1e-34).squareRoot()

        assertTrue(root.lower <= 0.0)
        assertTrue(root.upper < 1e-16)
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

    @Test
    fun `adding near the binary64 limit should decide the same sign in either operand order`() {
        val small = MeasuredReal.exact(3.0 * powerOfTwo(970))
        val large = MeasuredReal.exact(-Double.MAX_VALUE)

        val forward = small + large
        val reversed = large + small

        assertTrue(forward.isDecided)
        assertEquals(-1, forward.sign())
        assertEquals(reversed.hi, forward.hi)
        assertEquals(reversed.lo, forward.lo)
        assertEquals(0.0, forward.error)
    }
}
