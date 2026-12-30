package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PagedIntColumnTest {
    @Test
    fun `contiguous storage keeps column defaults and written values`() {
        val column = PagedIntColumn(257, -1, ContiguousColumnPromotion { true })
        column[0] = 2

        column[256] = 3

        assertTrue(column.isDense)
        assertEquals(listOf(2, -1, 3), listOf(column[0], column[255], column[256]))
    }
}
