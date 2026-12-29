package com.eignex.klause.formats.opb

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class OpbSyntaxTest {

    @Test
    fun `a single token can grow the statement past the last power of two`() {
        val length = (1 shl 30) + 1

        val capacity = opbStatementCapacity(OPB_STATEMENT_INITIAL_CHARS, 0, length)

        assertTrue(capacity >= length)
    }

    @Test
    fun `token offsets can grow when doubling would overflow`() {
        val full = 1 shl 30

        val capacity = opbStatementCapacity(full, full, 1)

        assertTrue(capacity > full)
    }

    @Test
    fun `a token must fit alongside the preceding characters`() {
        assertEquals(Int.MAX_VALUE, opbStatementCapacity(Int.MAX_VALUE, 1, Int.MAX_VALUE - 1))
        assertFailsWith<OpbFormatException> { opbStatementCapacity(Int.MAX_VALUE, 1, Int.MAX_VALUE) }
    }
}
