package com.eignex.klause.propagation

import com.eignex.klause.util.ContiguousColumnPromotion
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PagedPropagationIntsTest {
    @Test
    fun `an unfunded contiguous copy keeps a page releasable`() {
        val requests = mutableListOf<Long>()
        val column = PagedPropagationInts(257, -1, ContiguousColumnPromotion {
            requests.add(it)
            false
        })
        column[0] = 2
        column[256] = 3

        column[0] = -1

        assertEquals(listOf(518L), requests)
        assertEquals(256L * Int.SIZE_BYTES, column.unallocatedPageBytes(0))
    }

    @Test
    fun `contiguous storage keeps column defaults and written values`() {
        val column = PagedPropagationInts(257, -1, ContiguousColumnPromotion { true })
        column[0] = 2

        column[256] = 3

        assertTrue(column.isDense)
        assertEquals(listOf(2, -1, 3), listOf(column[0], column[255], column[256]))
    }
}
