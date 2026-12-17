package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class PagedByteColumnTest {
    @Test
    fun `the contiguous view sees later writes`() {
        val column = PagedByteColumn(257, ContiguousColumnPromotion { true })
        column[0] = 1
        column[256] = 2
        val view = assertNotNull(column.borrowContiguous())

        column[256] = 0

        assertEquals(0.toByte(), view[256])
    }
}
