package com.eignex.klause.formats.smtlib

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SmtBitVectorMagnitudeTest {
    @Test
    fun `magnitude words round trip across single word multi word and wide boundaries`() {
        val cases = listOf(
            1 to BIG_ZERO,
            1 to BIG_ONE,
            63 to (BIG_ONE shl 63) - BIG_ONE,
            64 to (BIG_ONE shl 64) - BIG_ONE,
            65 to (BIG_ONE shl 64),
            128 to (BIG_ONE shl 128) - BIG_ONE,
            129 to (BIG_ONE shl 128) + BIG_ONE,
            192 to (BIG_ONE shl 191) + (BIG_ONE shl 64) + BIG_ONE,
            256 to (BIG_ONE shl 256) - BIG_ONE,
            257 to (BIG_ONE shl 256) + (BIG_ONE shl 130) + BIG_ONE,
            513 to (BIG_ONE shl 512) + (BIG_ONE shl 255) + (BIG_ONE shl 63) + BIG_ONE,
        )

        for ((width, value) in cases) {
            val words = assertNotNull(smtBitVectorMagnitudeWords(value.toString(), width) {})
            val repacked = packBigIntMagnitudeWords(words, words.size) {}
            assertEquals(value, repacked)
            assertTrue(smtBitVectorNumeralFitsWidth(value.toString(), width))
        }
    }

    @Test
    fun `magnitude decoding rejects numerals wider than their declared bit width`() {
        val overflowCases = listOf(
            1 to (BIG_ONE shl 1),
            63 to (BIG_ONE shl 63),
            64 to (BIG_ONE shl 64),
            256 to (BIG_ONE shl 256),
        )

        for ((width, value) in overflowCases) {
            assertNull(smtBitVectorMagnitudeWords(value.toString(), width) {})
            assertFalse(smtBitVectorNumeralFitsWidth(value.toString(), width))
        }
    }

    @Test
    fun `wide magnitude unpacking preserves exact bit positions`() {
        val width = 1024
        val value = (BIG_ONE shl 1023) + (BIG_ONE shl 512) + (BIG_ONE shl 64) + BIG_ONE
        val words = assertNotNull(smtBitVectorMagnitudeWords(value.toString(), width) {})

        for (bit in 0 until width) {
            val expected = bit == 0 || bit == 64 || bit == 512 || bit == 1023
            assertEquals(expected, smtBitVectorWordBit(words, bit))
        }
    }

    @Test
    fun `wide magnitude unpacking honors cancellation`() {
        var polls = 0

        assertFailsWith<CancellationException> {
            unpackBigIntMagnitudeWords((BIG_ONE shl 1024) - BIG_ONE) {
                if (++polls >= 4) throw CancellationException("cancelled")
            }
        }
    }
}
