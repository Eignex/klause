package com.eignex.klause.formats.nl

import kotlin.test.Test
import kotlin.test.assertTrue

class NlBinaryRecordsTest {
    @Test
    fun `binary real records should retain the sign of a written zero`() {
        for (littleEndian in listOf(true, false)) {
            val encoded = ByteArray(9).apply {
                this[0] = 'n'.code.toByte()
                this[if (littleEndian) lastIndex else 1] = Byte.MIN_VALUE
            }
            val chunks = listOf(encoded).iterator()
            val records = NlBinaryRecords(
                NlBytes { if (chunks.hasNext()) chunks.next() else null },
                NlBinaryFormat(littleEndian, integerBytes = 4, opcodeBytes = 4),
            )

            val expression = records.read("numeric expression", NlRecordKind.EXPRESSION)

            assertTrue(expression.taggedNegative())
        }
    }
}
