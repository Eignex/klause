package com.eignex.klause.propagation

import kotlin.test.Test
import kotlin.test.assertContentEquals

class NativePostingHandlesTest {
    @Test
    fun `compact postings should retain all handle bits across words and pages`() {
        val start = NATIVE_POSTING_SIZE - 4
        val handles = intArrayOf(0xfedcba, 0xabcdef, 0xf0ff00, 0xffffff, 0x123456)
        val postings = NativePostingHandles(start.toLong() + handles.size, compact = true)

        for (i in handles.indices.reversed()) postings.writeFresh(start + i, handles[i])

        assertContentEquals(handles, IntArray(handles.size) { postings[start + it] })
    }
}
