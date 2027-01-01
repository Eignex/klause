package com.eignex.klause.formats

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DecimalLiteralTest {
    @Test
    fun `unsigned decimal fraction accepts scales past one hundred thousand`() {
        val tiny = assertNotNull(parseUnsignedDecimal("1e-100001")?.toFraction())
        val large = assertNotNull(parseUnsignedDecimal("1e100001")?.toFraction())

        assertEquals(BIG_ONE, tiny.num)
        assertEquals(BIG_ONE, large.den)
        assertEquals(large.num, tiny.den)
    }

    @Test
    fun `decimal expansion stops cleanly when caller checkpoint cancels`() {
        val parsed = assertNotNull(parseUnsignedDecimal("1e-5000000"))
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 1_000L }, WorkMeter { work += it })

        assertFailsWith<CancellationException> {
            parsed.toFraction { units ->
                if (control.stoppedAfter(units)) throw CancellationException("interrupted")
            }
        }
    }

    @Test
    fun `scales past BigInt representable width return null`() {
        assertNull(parseUnsignedDecimal("1e646456993"))
        assertNull(parseUnsignedDecimal("1e-646456993"))
        assertNull(parseUnsignedDecimal("1000e646456992"))
    }

    @Test
    fun `small integer queries and comparisons avoid expanding large decimal scales`() {
        assertEquals(10L, assertNotNull(parseUnsignedDecimal("10")).smallIntOrNull())
        assertEquals(100L, assertNotNull(parseUnsignedDecimal("1e2")).smallIntOrNull())
        val minLong = assertNotNull(parseUnsignedDecimal("9223372036854775808")).negated()
        assertEquals(Long.MIN_VALUE, minLong.smallIntOrNull())
        assertNull(assertNotNull(parseUnsignedDecimal("1e19")).smallIntOrNull())

        val huge = assertNotNull(parseUnsignedDecimal("1e5000000"))
        assertEquals(-1, compareNonNegativeDecimalIntegers(SourceNumber.ZERO, huge))
        assertEquals(-1, compareNonNegativeDecimalIntegers(SourceNumber.ONE, huge))
        assertEquals(1, compareNonNegativeDecimalIntegers(huge, SourceNumber.ONE))
        assertEquals(0, compareNonNegativeDecimalIntegers(huge, huge))
    }

    @Test
    fun `signed decimal double parser should match string conversion bit for bit`() {
        val valid = listOf(
            "0", "-0", "+0", "0.000", "-0.000", "1", "-1", "+42",
            "0.1", "-0.1", "0.25", "1.500", "0.005", "100.00", ".5", "5.",
            "999999999999999", "-999999999999999", "9007199254740993",
            "123456789012345e-22", "123456789012345e22", "1e-23", "1e23",
            "1e-308", "1e-324", "1.7976931348623157e308", "100000000000000000000",
            "100000000000000000001", "-0e1000",
        )
        for (token in valid) {
            val expected = token.toDouble()
            val actual = parseSignedDecimalDouble(token, 0, token.length)
            assertEquals(expected.toRawBits(), actual.toRawBits(), token)
        }
        assertEquals(1.5e-3.toRawBits(), parseSignedDecimalDouble("1.5D-3", 0, 6, allowDExponent = true).toRawBits())
        assertEquals((-2.5e4).toRawBits(), parseSignedDecimalDouble("-2.5d+4", 0, 7, allowDExponent = true).toRawBits())
        assertTrue(parseSignedDecimalDouble("1.5D-3", 0, 6, allowDExponent = false).isNaN())
        assertTrue(parseSignedDecimalDouble("1e400", 0, 5, allowInfinite = false).isNaN())
        assertEquals(Double.POSITIVE_INFINITY, parseSignedDecimalDouble("1e400", 0, 5, allowInfinite = true))
        val invalid = listOf(
            "", ".", "+", "-", "+-1", "-+1", "NaN", "Infinity", "0x1p0", "1.0f", "1.0d",
            "1e", "1e+", "1e-", "1e99999999999999999999",
        )
        for (token in invalid) {
            assertTrue(parseSignedDecimalDouble(token, 0, token.length, allowDExponent = true).isNaN(), token)
        }
    }

    @Test
    fun `unsigned decimal scanner should backtrack when exponent marker lacks digits`() {
        assertEquals(1, scanUnsignedDecimalEnd("2e", 0))
        assertEquals(1, scanUnsignedDecimalEnd("2e+x", 0))
        assertEquals(4, scanUnsignedDecimalEnd("2e+3x", 0))
        assertEquals(2, scanUnsignedDecimalEnd(".5y", 0))
        assertEquals(-1, scanUnsignedDecimalEnd(".y", 0))
    }

    @Test
    fun `a zero mantissa accepts exponents across the signed long range`() {
        assertTrue(assertNotNull(parseUnsignedDecimal("0e9223372036854775807")).isZero)
        assertTrue(assertNotNull(parseUnsignedDecimal("0e-9223372036854775808")).isZero)
        assertNull(parseUnsignedDecimal("0e9223372036854775808"))
    }
}
