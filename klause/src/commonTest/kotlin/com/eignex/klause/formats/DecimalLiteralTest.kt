package com.eignex.klause.formats

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class DecimalLiteralTest {
    @Test
    fun `unsigned decimal fraction accepts scales past one hundred thousand`() {
        val tiny = assertNotNull(unsignedDecimalFraction("1e-100001"))
        val large = assertNotNull(unsignedDecimalFraction("1e100001"))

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
            parsed.toBigFraction { units ->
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

        val huge = SourceNumber.of(assertNotNull(parseUnsignedDecimal("1e5000000")))
        assertEquals(-1, compareNonNegativeDecimalIntegers(SourceNumber.ZERO, huge))
        assertEquals(-1, compareNonNegativeDecimalIntegers(SourceNumber.ONE, huge))
        assertEquals(1, compareNonNegativeDecimalIntegers(huge, SourceNumber.ONE))
        assertEquals(0, compareNonNegativeDecimalIntegers(huge, huge))
    }
}
