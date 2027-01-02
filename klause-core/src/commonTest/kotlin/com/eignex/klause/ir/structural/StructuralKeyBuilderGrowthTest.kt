package com.eignex.klause.ir.structural

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

class StructuralKeyBuilderGrowthTest {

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
