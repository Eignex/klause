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
        for (size in intArrayOf(0, 1, 16, 17, 256, 257, 4096, 4097)) {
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
    }

    @Test
    fun `double vector single updates keep snapshots independent and honor signed zero`() {
        val base = LpDoubleVector.build(300) { if (it == 17) 0.0 else it.toDouble() }
        var copies = 0

        val unchanged = base.with(17, 0.0) { work, _ -> copies += work }
        assertSame(base, unchanged)
        assertEquals(0, copies)

        val negZero = base.with(17, -0.0) { work, _ -> copies += work }
        assertNotSame(base, negZero)
        assertTrue(copies > 0)
        assertEquals(0.0.toRawBits(), base[17].toRawBits())
        assertEquals((-0.0).toRawBits(), negZero[17].toRawBits())

        val branchA = negZero.with(0, -10.0).with(255, 99.5).with(299, 42.0)
        val branchB = negZero.with(0, 10.0).with(256, -7.25)

        assertEquals(0.0, base[0])
        assertEquals((-0.0).toRawBits(), negZero[17].toRawBits())
        assertEquals(255.0, negZero[255])
        assertEquals(256.0, negZero[256])
        assertEquals(-10.0, branchA[0])
        assertEquals(99.5, branchA[255])
        assertEquals(256.0, branchA[256])
        assertEquals(42.0, branchA[299])
        assertEquals(10.0, branchB[0])
        assertEquals(255.0, branchB[255])
        assertEquals(-7.25, branchB[256])
        assertEquals(299.0, branchB[299])
    }

    @Test
    fun `double vector sorted batch updates copy each touched chunk once and stay within work bound`() {
        val size = 500
        val base = LpDoubleVector.build(size) { it.toDouble() }
        val indices = intArrayOf(0, 1, 15, 16, 255, 256, 499)
        val values = DoubleArray(indices.size) { -(indices[it] + 1).toDouble() }
        var work = 0L

        val updated = base.withSorted(indices, values) { entries, _ -> work += entries }

        assertTrue(work <= LpDoubleVector.updateCopyWorkBound(size, indices.size))
        assertTrue(work < size.toLong())
        for (index in 0 until size) {
            assertEquals(index.toDouble(), base[index])
        }
        val expected = DoubleArray(size) { it.toDouble() }
        for (pos in indices.indices) expected[indices[pos]] = values[pos]
        assertContentEquals(expected, updated.toDoubleArray())

        var noopWork = 0L
        assertSame(updated, updated.withSorted(indices, values) { entries, _ -> noopWork += entries })
        assertEquals(0L, noopWork)
    }

    @Test
    fun `double vector mapChanged shares untouched chunks and declines NaN atomically`() {
        val base = LpDoubleVector.build(300) { it.toDouble() }
        var sameWork = 0L
        assertSame(base, base.mapChanged({ entries, _ -> sameWork += entries }) { it.toDouble() })
        assertEquals(0L, sameWork)

        var oneWork = 0L
        val edited = base.mapChanged({ entries, _ -> oneWork += entries }) {
            if (it == 200) -5.5 else it.toDouble()
        }
        assertTrue(oneWork < base.size.toLong())
        assertEquals(200.0, base[200])
        assertEquals(-5.5, edited[200])
        assertEquals(199.0, edited[199])

        val declined = edited.mapChangedOrNull { if (it == 250) Double.NaN else it.toDouble() }
        assertNull(declined)
        assertEquals(-5.5, edited[200])
    }

    @Test
    fun `double vector sequential single-column updates stay subquadratic`() {
        val size = 1024
        var current = LpDoubleVector.build(size) { 0.0 }
        var totalWork = 0L
        val maxSingle = LpDoubleVector.updateCopyWorkBound(size, 1)

        for (index in 0 until size) {
            var stepWork = 0L
            current = current.with(index, index + 1.0) { entries, _ -> stepWork += entries }
            assertTrue(stepWork <= maxSingle)
            totalWork += stepWork
        }

        assertTrue(totalWork < size.toLong() * 48L)
        for (index in 0 until size) assertEquals(index + 1.0, current[index])
    }

    @Test
    fun `bit vector preserves values and snapshot isolation across chunk boundaries`() {
        for (size in intArrayOf(0, 1, 63, 64, 65, 1024, 1025)) {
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

        val size = 1200
        val base = LpBitVector.build(size) { false }
        var noopCopies = 0
        assertSame(base, base.with(1024, false) { work, _ -> noopCopies += work })
        assertEquals(0, noopCopies)

        val indices = intArrayOf(0, 1, 63, 64, 1023, 1024, 1199)
        val flags = BooleanArray(indices.size) { true }
        var batchWork = 0L
        val set = base.withSorted(indices, flags) { work, _ -> batchWork += work }
        val cleared = set.with(64, false).with(1024, false)

        assertTrue(batchWork > 0L)
        for (index in indices) assertFalse(base[index])
        for (index in indices) assertTrue(set[index])
        assertFalse(cleared[64])
        assertFalse(cleared[1024])
        assertTrue(cleared[63])
        assertTrue(cleared[1023])
        assertTrue(cleared[1199])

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
