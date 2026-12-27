package com.eignex.klause.factor

import kotlin.test.Test
import kotlin.test.assertEquals

class ViolationDegreeTest {

    private fun bitLengthByLoop(extra: Long): Int {
        var e = extra
        var bits = 0
        while (e > 0L) {
            e = e shr 1
            bits++
        }
        return bits
    }

    @Test
    fun `residual above the soft cap should match the log loop reference`() {
        val cap = 16
        for (raw in longArrayOf(17, 18, 31, 32, 33, 100, 1000, 1 shl 20, Long.MAX_VALUE)) {
            val expected = cap + bitLengthByLoop(raw - cap)
            assertEquals(expected, compressViolation(raw, cap), "raw=$raw")
        }
    }

    @Test
    fun `zero soft cap should give a pure log scale`() {
        for (raw in longArrayOf(1, 2, 3, 4, 7, 8, 1024)) {
            assertEquals(bitLengthByLoop(raw), compressViolation(raw, 0), "raw=$raw")
        }
    }

    @Test
    fun `large soft cap should saturate at int max instead of wrapping negative`() {
        for (raw in longArrayOf(Int.MAX_VALUE.toLong(), Int.MAX_VALUE.toLong() + 1L, Long.MAX_VALUE)) {
            assertEquals(Int.MAX_VALUE, compressViolation(raw, Int.MAX_VALUE), "raw=$raw")
        }
        assertEquals(Int.MAX_VALUE, compressViolation(Long.MAX_VALUE, Int.MAX_VALUE - 10))
    }

    @Test
    fun `negative soft cap should clamp to zero instead of returning negative degrees`() {
        assertEquals(1, compressViolation(1L, -1))
        assertEquals(63, compressViolation(Long.MAX_VALUE, Int.MIN_VALUE))
    }
}
