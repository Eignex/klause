package com.eignex.klause.formats.opb

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class OpbSyntaxTest {

    @Test
    fun `a token must fit alongside the preceding characters`() {
        assertEquals(Int.MAX_VALUE, opbStatementCapacity(Int.MAX_VALUE, 1, Int.MAX_VALUE - 1))
        assertFailsWith<OpbFormatException> { opbStatementCapacity(Int.MAX_VALUE, 1, Int.MAX_VALUE) }
    }
}
