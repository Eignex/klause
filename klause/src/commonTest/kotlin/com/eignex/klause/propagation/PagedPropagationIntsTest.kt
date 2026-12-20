package com.eignex.klause.propagation

import com.eignex.klause.util.ContiguousColumnPromotion
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PagedPropagationIntsTest {
    @Test
    fun `contiguous storage keeps column defaults and written values`() {
        val column = PagedPropagationInts(257, -1, ContiguousColumnPromotion { true })
        column[0] = 2

        column[256] = 3

        assertTrue(column.isDense)
        assertEquals(listOf(2, -1, 3), listOf(column[0], column[255], column[256]))
    }
}
