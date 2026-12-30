package com.eignex.klause.ir.intdomain

import com.eignex.klause.ir.includeInteriorValues
import com.eignex.klause.ir.values
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFails
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class BitsetDomainTest {
    @Test
    fun `excludeValue should update max when removing the current max`() {
        var d = ContiguousDomain(10, 30).excludeValue(15)
        d = d.excludeValue(30)
        assertEquals(29, d.max)
        d = d.excludeValue(29)
        assertEquals(28, d.max)
    }

    @Test
    fun `excludeValue should advance past a chain of removed endpoints`() {
        var d = ContiguousDomain(0, 30).excludeValue(20)
        for (v in 0..5) d = d.excludeValue(v.toLong())
        assertEquals(6, d.min)
        d = d.excludeValue(6)
        assertEquals(7, d.min)
        assertFalse(20 in d)
    }

    @Test
    fun `withMinAtLeast should advance past cleared bits`() {
        val d = ContiguousDomain(0, 20).excludeValue(3).excludeValue(4)
        val tightened = d.withMinAtLeast(3)
        assertEquals(5, tightened.min)
        assertTrue(5 in tightened)
        assertTrue(4 !in tightened)
    }

    @Test
    fun `includeInteriorValue should restore removed interior value`() {
        val d = ContiguousDomain(0, 20).excludeValue(10)
        val restored = d.includeInteriorValue(10)
        assertTrue(10 in restored)
        assertEquals(21, restored.values.size)
    }

    @Test
    fun `forEachHoleInRange should emit only holes in requested range`() {
        val d = ContiguousDomain(0, 20).excludeValue(5).excludeValue(9)
        val holes = mutableListOf<Long>()
        d.forEachHoleInRange(-10, 8) { holes.add(it) }
        assertEquals(listOf(5L), holes)
    }

    @Test
    fun `withMinAtLeast should clear bits below and update min`() {
        var d = ContiguousDomain(0, 100).excludeValue(50)
        d = d.withMinAtLeast(40)
        assertEquals(40, d.min)
        assertEquals(100, d.max)
        assertTrue(40 in d)
        assertFalse(39 in d)
        assertFalse(50 in d)
    }

    @Test
    fun `withMaxAtMost should clear bits above and update max`() {
        var d = ContiguousDomain(0, 100).excludeValue(50)
        d = d.withMaxAtMost(60)
        assertEquals(0, d.min)
        assertEquals(60, d.max)
        assertFalse(50 in d)
        assertFalse(61 in d)
        assertTrue(60 in d)
    }

    @Test
    fun `valueAt should walk set bits in order`() {
        val d = ContiguousDomain(5, 20).excludeValue(10).excludeValue(15)
        val expected = (5..20).filter { it != 10 && it != 15 }
        for ((i, v) in expected.withIndex()) {
            assertEquals(v.toLong(), d.values.valueAt(i), "valueAt($i)")
        }
    }

    @Test
    fun `forEach should visit the expected sequence`() {
        val d = ContiguousDomain(0, 80).excludeValue(40)
        val seen = mutableListOf<Long>()
        d.values.forEach { seen.add(it) }
        val expected = (0..80).filter { it != 40 }.map { it.toLong() }
        assertEquals(expected, seen)
    }

    @Test
    fun `excludeValue should refuse to empty the domain`() {
        var d = ContiguousDomain(0, 4).excludeValue(2)
        d = d.excludeValue(0)
        d = d.excludeValue(4)
        d = d.excludeValue(3)
        assertEquals(1, d.values.size)
        assertFails { d.excludeValue(1) }
    }

    @Test
    fun `multi-word bitset bound tightening should preserve holes and collapse cleanly`() {
        val base = ContiguousDomain(0, 200).excludeValue(10).excludeValue(100).excludeValue(150)
        val narrow = base.withMinAtLeast(70).withMaxAtMost(120)
        assertEquals(70, narrow.min)
        assertEquals(120, narrow.max)
        assertFalse(100 in narrow)
        assertTrue(99 in narrow)
        assertTrue(101 in narrow)
        assertEquals(50, narrow.values.size)
        assertEquals(99, narrow.lower(100))
        assertEquals(101, narrow.higher(100))
        assertEquals(99, narrow.lower(101))
        assertEquals(101, narrow.higher(99))
        // Tightening past all holes produces a contiguous domain.
        val gapFree = narrow.withMinAtLeast(101)
        assertEquals(101, gapFree.min)
        assertEquals(120, gapFree.max)
        assertEquals(0L, gapFree.holeCount)
        assertEquals(20, gapFree.values.size)
        // Original domain remains immutable.
        assertTrue(10 !in base)
        assertTrue(50 in base)
        assertTrue(150 !in base)
        assertEquals(198, base.values.size)
    }

    @Test
    fun `excludeValues should handle single-word and multi-word bitset domains`() {
        val small = ContiguousDomain(0, 30).excludeValue(5)
        val smallOut = small.excludeValues(longArrayOf(-2, 0, 5, 10, 30, 40))!!
        assertEquals(1, smallOut.min)
        assertEquals(29, smallOut.max)
        assertFalse(5 in smallOut)
        assertFalse(10 in smallOut)
        assertEquals(27, smallOut.values.size)
        assertTrue(small.excludeValues(longArrayOf(5, 99)) === small)

        val wide = ContiguousDomain(0, 200).excludeValue(64).excludeValue(128)
        val wideOut = wide.excludeValues(longArrayOf(0, 63, 64, 65, 128, 200))!!
        assertEquals(1, wideOut.min)
        assertEquals(199, wideOut.max)
        assertFalse(63 in wideOut)
        assertFalse(64 in wideOut)
        assertFalse(65 in wideOut)
        assertFalse(128 in wideOut)
        assertTrue(62 in wideOut)
        assertTrue(66 in wideOut)
        assertEquals(195, wideOut.values.size)
        assertEquals(62, wideOut.lower(66))
        assertEquals(66, wideOut.higher(62))
    }

    @Test
    fun `includeInteriorValues should restore partial holes in bitset domains`() {
        val cases = listOf(
            Triple(
                ContiguousDomain(0L, 30L).excludeValue(5L).excludeValue(12L).excludeValue(25L),
                longArrayOf(5L, 25L),
                longArrayOf(12L),
            ),
            Triple(
                ContiguousDomain(0L, 200L).excludeValues(longArrayOf(63L, 64L, 127L, 128L, 190L))!!,
                longArrayOf(63L, 128L, 190L),
                longArrayOf(64L, 127L),
            ),
        )
        for ((domain, restore, remainingHoles) in cases) {
            val restored = domain.includeInteriorValues(restore)

            assertTrue(restored is BitsetDomain)
            assertEquals(domain.valueCount + restore.size, restored.valueCount)
            for (v in restore) assertTrue(v in restored)
            for (h in remainingHoles) assertFalse(h in restored)
        }
    }

    @Test
    fun `includeInteriorValues should collapse bitset to contiguous when all holes are restored`() {
        val cases = listOf(
            ContiguousDomain(0L, 30L) to longArrayOf(5L, 12L, 25L),
            ContiguousDomain(0L, 200L) to longArrayOf(63L, 64L, 127L, 128L, 190L),
        )
        for ((full, holes) in cases) {
            val carved = full.excludeValues(holes)!!

            val restored = carved.includeInteriorValues(holes)

            assertTrue(restored is ContiguousDomain)
            assertEquals(full, restored)
        }
    }

    @Test
    fun `includeInteriorValues should reject unsorted duplicate and boundary inputs`() {
        val wide = ContiguousDomain(0L, 200L).excludeValues(longArrayOf(63L, 64L, 127L, 128L))!!
        val invalidInputs = listOf(
            longArrayOf(128L, 64L),
            longArrayOf(64L, 64L),
            longArrayOf(0L, 64L),
            longArrayOf(64L, 200L),
        )
        for (invalid in invalidInputs) {
            assertFailsWith<IllegalArgumentException> { wide.includeInteriorValues(invalid) }
        }

        val valid = wide.includeInteriorValues(longArrayOf(64L, 128L))
        assertTrue(64L in valid && 128L in valid)
    }
}
