package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertEquals

class PagedPropagationIntsTest {
    @Test
    fun `clearing the first sole page value preserves another live value`() {
        val column = PagedPropagationInts(250, -1)
        column[249] = 3
        column[2] = 7

        column[249] = -1

        assertEquals(7, column[2])
    }

    @Test
    fun `clearing the last sole page value releases its capacity`() {
        val column = PagedPropagationInts(250)
        val emptyBytes = column.primitiveBytes
        column[2] = 3
        column[249] = 7
        column[2] = 0

        column[249] = 0

        assertEquals(emptyBytes, column.primitiveBytes)
    }
}
