package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertEquals

class LubyIteratorTest {

    @Test
    fun `reset should replay the canonical Luby sequence`() {
        val luby = LubyIterator()
        val expected = listOf(1L, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8)
        assertEquals(expected, List(expected.size) { luby.value.also { luby.advance() } })
        luby.reset()
        assertEquals(expected.take(3), List(3) { luby.value.also { luby.advance() } })
    }
}
