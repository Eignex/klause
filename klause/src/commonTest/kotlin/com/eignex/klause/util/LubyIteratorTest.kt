package com.eignex.klause.util

import kotlin.test.Test
import kotlin.test.assertEquals

class LubyIteratorTest {

    @Test
    fun `iterator should yield the canonical prefix`() {
        val luby = LubyIterator()
        val terms = List(15) { luby.value.also { luby.advance() } }
        assertEquals(listOf(1L, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8), terms)
    }

    @Test
    fun `reset should start the sequence again`() {
        val luby = LubyIterator()
        repeat(6) { luby.advance() }
        luby.reset()
        assertEquals(listOf(1L, 1, 2), List(3) { luby.value.also { luby.advance() } })
    }
}
