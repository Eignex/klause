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
}
