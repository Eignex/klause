package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotSame
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpPersistentVectorsTest {
    @Test
    fun `double vector preserves values across single and multi-level boundaries`() {
        for (size in intArrayOf(0, 1, 32, 33, 1024, 1025)) {
            val vector = LpDoubleVector.build(size) { index -> (index * 3 - 5) * 0.25 }

            assertEquals(size, vector.size)
            val flat = vector.toDoubleArray()
            assertEquals(size, flat.size)
            for (index in 0 until size) {
                val expected = (index * 3 - 5) * 0.25
                assertEquals(expected.toRawBits(), vector[index].toRawBits())
                assertEquals(expected.toRawBits(), flat[index].toRawBits())
            }
            assertFailsWith<IndexOutOfBoundsException> { vector[-1] }
            assertFailsWith<IndexOutOfBoundsException> { vector[size] }
        }

        val deep = LpDoubleVector.build(32_769) { it.toDouble() }
        val edited = deep.with(32_768, -9.5).with(1024, -1.5)
        for (index in intArrayOf(0, 31, 32, 1023, 1025, 32_767)) {
            assertEquals(index.toDouble(), edited[index])
        }
        assertEquals(32_768.0, deep[32_768])
        assertEquals(-9.5, edited[32_768])
        assertEquals(-1.5, edited[1024])
    }

    @Test
    fun `double vector single updates keep snapshots independent and honor signed zero`() {
        val base = LpDoubleVector.build(1100) { if (it == 33) 0.0 else it.toDouble() }

        val unchanged = base.with(33, 0.0)
        assertSame(base, unchanged)

        val negZero = base.with(33, -0.0)
        assertNotSame(base, negZero)
        assertEquals(0.0.toRawBits(), base[33].toRawBits())
        assertEquals((-0.0).toRawBits(), negZero[33].toRawBits())

        val branchA = negZero.with(0, -10.0).with(1023, 99.5).with(1099, 42.0)
        val branchB = negZero.with(0, 10.0).with(1024, -7.25)

        assertEquals(0.0, base[0])
        assertEquals((-0.0).toRawBits(), negZero[33].toRawBits())
        assertEquals(1023.0, negZero[1023])
        assertEquals(1024.0, negZero[1024])
        assertEquals(-10.0, branchA[0])
        assertEquals(99.5, branchA[1023])
        assertEquals(1024.0, branchA[1024])
        assertEquals(42.0, branchA[1099])
        assertEquals(10.0, branchB[0])
        assertEquals(1023.0, branchB[1023])
        assertEquals(-7.25, branchB[1024])
        assertEquals(1099.0, branchB[1099])
    }

    @Test
    fun `double vector sorted batch updates copy each touched chunk once and stay within work bound`() {
        val size = 1100
        val base = LpDoubleVector.build(size) { it.toDouble() }
        val indices = intArrayOf(0, 1, 31, 32, 1023, 1024, 1099)
        val values = DoubleArray(indices.size) { -(indices[it] + 1).toDouble() }
        var leafCopies = 0L

        val updated = base.withSorted(indices, values) { leafValues, _ -> leafCopies += leafValues }

        assertTrue(leafCopies <= LpDoubleVector.updateCopyWorkBound(size, indices.size))
        assertTrue(leafCopies < size.toLong())
        for (index in 0 until size) {
            assertEquals(index.toDouble(), base[index])
        }
        val expected = DoubleArray(size) { it.toDouble() }
        for (pos in indices.indices) expected[indices[pos]] = values[pos]
        assertContentEquals(expected, updated.toDoubleArray())
        assertSame(updated, updated.withSorted(indices, values))
    }

    @Test
    fun `double vector mapChanged shares untouched chunks and declines NaN atomically`() {
        val base = LpDoubleVector.build(1100) { it.toDouble() }
        assertSame(base, base.mapChanged { it.toDouble() })

        var copiedValues = 0L
        val edited = base.mapChanged({ leafValues, _ -> copiedValues += leafValues }) {
            if (it == 500) -5.5 else it.toDouble()
        }
        assertTrue(copiedValues < base.size.toLong())
        assertEquals(500.0, base[500])
        assertEquals(-5.5, edited[500])
        assertEquals(499.0, edited[499])

        val declined = edited.mapChangedOrNull { if (it == 700) Double.NaN else it.toDouble() }
        assertNull(declined)
        assertEquals(-5.5, edited[500])
    }

    @Test
    fun `double vector sequential single-column updates stay subquadratic`() {
        val size = 1024
        var current = LpDoubleVector.build(size) { 0.0 }
        var totalEntries = 0L
        val maxLeaf = LpDoubleVector.updateCopyWorkBound(size, 1)

        for (index in 0 until size) {
            var stepLeaf = 0L
            current = current.with(index, index + 1.0) { leafValues, spineRefs ->
                stepLeaf += leafValues
                totalEntries += leafValues + spineRefs
            }
            assertTrue(stepLeaf <= maxLeaf)
        }

        assertTrue(totalEntries < size.toLong() * 96L)
        for (index in 0 until size) assertEquals(index + 1.0, current[index])
    }

    @Test
    fun `bit vector preserves values and snapshot isolation across chunk boundaries`() {
        for (size in intArrayOf(0, 1, 63, 64, 65, 2048, 2049)) {
            val base = LpBitVector.build(size) { it % 7 == 0 }
            val flat = base.toBooleanArray()
            assertEquals(size, flat.size)
            val visited = ArrayList<Int>()
            assertTrue(
                base.forEachSetBit {
                    visited.add(it)
                    true
                },
            )
            val expectedSet = (0 until size).filter { it % 7 == 0 }
            assertEquals(expectedSet, visited)
            for (index in 0 until size) {
                assertEquals(index % 7 == 0, base[index])
                assertEquals(index % 7 == 0, flat[index])
            }
        }

        val size = 2200
        val base = LpBitVector.build(size) { false }
        assertSame(base, base.with(2048, false))

        val indices = intArrayOf(0, 1, 63, 64, 2047, 2048, 2199)
        val flags = BooleanArray(indices.size) { true }
        val set = base.withSorted(indices, flags)
        val cleared = set.with(64, false).with(2048, false)

        assertNotSame(base, set)
        for (index in indices) assertFalse(base[index])
        for (index in indices) assertTrue(set[index])
        assertFalse(cleared[64])
        assertFalse(cleared[2048])
        assertTrue(cleared[63])
        assertTrue(cleared[2047])
        assertTrue(cleared[2199])

        val stopped = ArrayList<Int>()
        assertFalse(
            set.forEachSetBit {
                stopped.add(it)
                it != 64
            },
        )
        assertEquals(listOf(0, 1, 63, 64), stopped)
    }
}
