package com.eignex.klause.util

import com.eignex.util.collections.MutableIntLongMap
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

class SparseLongRowTest {
    @Test
    fun `row identity uses sorted nonzero coefficients and both interval sides`() {
        val terms = MutableIntLongMap().apply {
            put(9, Long.MIN_VALUE)
            put(2, 0L)
            put(1, Long.MAX_VALUE)
        }
        val reversed = MutableIntLongMap().apply {
            put(1, Long.MAX_VALUE)
            put(9, Long.MIN_VALUE)
        }

        val row = SparseLongRow.of(terms, lower = Long.MIN_VALUE, upper = Long.MAX_VALUE)
        val equivalent = SparseLongRow.of(reversed, lower = Long.MIN_VALUE, upper = Long.MAX_VALUE)

        assertEquals(
            listOf(1 to Long.MAX_VALUE, 9 to Long.MIN_VALUE),
            List(row.size) { row.columnAt(it) to row.coefficientAt(it) },
        )
        assertEquals(row, equivalent)
        assertEquals(row.hashCode(), equivalent.hashCode())
        assertNotEquals(row, SparseLongRow.of(reversed, upper = Long.MAX_VALUE))
    }
}
