package com.eignex.klause.ir

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class StructuralKeyGrowthTest {

    @Test
    fun `a length prefixed segment can grow past the last power of two`() {
        val entries = 1 shl 30

        val capacity = structuralKeyCapacity(STRUCTURAL_KEY_INITIAL_CAPACITY, 1, entries)

        assertTrue(capacity > entries)
    }

    @Test
    fun `a segment must fit together with its length word`() {
        assertEquals(Int.MAX_VALUE, structuralKeyCapacity(Int.MAX_VALUE, 1, Int.MAX_VALUE - 1))
        assertFailsWith<IllegalStateException> { structuralKeyCapacity(Int.MAX_VALUE, 1, Int.MAX_VALUE) }
    }

    @Test
    fun `both words of each pair must fit in the payload`() {
        val pairs = Int.MAX_VALUE / 2

        assertEquals(Int.MAX_VALUE, structuralKeyCapacity(Int.MAX_VALUE, 1, pairs, wordsPerEntry = 2))
        assertFailsWith<IllegalStateException> { structuralKeyCapacity(Int.MAX_VALUE, 1, pairs + 1, wordsPerEntry = 2) }
    }
}
