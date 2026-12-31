package com.eignex.klause.util.rows

import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.CheckedLongOverflowException
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotEquals
import kotlin.test.assertSame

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

    @Test
    fun `snapshot canonicalizes unsorted repeated and zero terms without sharing input arrays`() {
        val columns = intArrayOf(3, 1, 3, 2, 0, 2)
        val coefficients = longArrayOf(4L, 0L, -1L, 5L, 7L, -5L)

        val row = SparseLongRow.snapshot(columns, coefficients)
        columns.fill(9)
        coefficients.fill(9L)

        assertContentEquals(intArrayOf(0, 3), row.copyColumns())
        assertContentEquals(longArrayOf(7L, 3L), row.copyCoefficients())
    }

    @Test
    fun `take rejects overflowing duplicate sums`() {
        assertFailsWith<CheckedLongOverflowException> {
            SparseLongRow.take(intArrayOf(2, 2), longArrayOf(Long.MAX_VALUE, 1L))
        }
    }

    @Test
    fun `remappedTerms re-sorts merges collisions and keeps identity when unchanged`() {
        val row = SparseLongRow.take(intArrayOf(1, 3, 4), longArrayOf(2L, -2L, 5L), lower = 1L, upper = 9L)

        assertSame(row, row.remappedTerms { it })

        val remapped = row.remappedTerms { if (it == 3) 4 else 5 - it }

        assertContentEquals(intArrayOf(1), remapped.copyColumns())
        assertContentEquals(longArrayOf(5L), remapped.copyCoefficients())
        assertEquals(1L, remapped.lower)
        assertEquals(9L, remapped.upper)
    }
}
