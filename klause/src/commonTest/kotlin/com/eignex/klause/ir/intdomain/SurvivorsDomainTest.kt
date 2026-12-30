package com.eignex.klause.ir.intdomain

import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.includeInteriorValues
import com.eignex.klause.ir.values
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class SurvivorsDomainTest {

    @Test
    fun `hole iteration should stop at the largest signed word`() {
        val domain = SurvivorsDomain(
            Long.MAX_VALUE - 4, Long.MAX_VALUE,
            longArrayOf(Long.MAX_VALUE - 4, Long.MAX_VALUE - 2, Long.MAX_VALUE),
        )
        val holes = mutableListOf<Long>()

        domain.forEachHoleInRange(Long.MAX_VALUE - 4, Long.MAX_VALUE) {
            assertTrue(holes.size < 2)
            holes.add(it)
        }

        assertEquals(listOf(Long.MAX_VALUE - 3, Long.MAX_VALUE - 1), holes)
    }

    @Test
    fun `hole count should subtract survivors before saturating`() {
        val cases = listOf(
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, 0),
            longArrayOf(-1, 0, Long.MAX_VALUE),
        )
        for (values in cases) {
            val domain = intDomainFromSurvivors(values)

            assertEquals(Long.MAX_VALUE - 1, domain.holeCount)
        }
    }

    @Test
    fun `valueCount should count signed word survivors regardless of span`() {
        val cases = listOf(
            longArrayOf(Long.MIN_VALUE, 0, Long.MAX_VALUE),
            longArrayOf(Long.MIN_VALUE, -1),
            longArrayOf(-1, Long.MAX_VALUE),
        )
        for (values in cases) {
            val domain = intDomainFromSurvivors(values)

            assertEquals(values.size.toLong(), domain.valueCount)
        }
    }

    @Test
    fun `excludeValue should return same instance when value is absent`() {
        val d = SurvivorsDomain(1, 10, longArrayOf(1, 3, 7, 10))
        val e = d.excludeValue(5)
        assertTrue(e === d)
    }

    @Test
    fun `includeInteriorValue should insert value in sorted order`() {
        val d = SurvivorsDomain(1, 9, longArrayOf(1, 4, 9))
        val e = d.includeInteriorValue(6)
        val seen = mutableListOf<Long>()
        e.values.forEach { seen.add(it) }
        assertEquals(listOf(1L, 4L, 6L, 9L), seen)
    }

    @Test
    fun `withMaxAtMost should keep survivors at or below the bound`() {
        val d = SurvivorsDomain(1, 20, longArrayOf(1, 5, 9, 20))
        val e = d.withMaxAtMost(9)
        assertEquals(1, e.min)
        assertEquals(9, e.max)
        assertEquals(3, e.values.size)
        assertTrue(20 !in e)
    }

    @Test
    fun `includeInteriorValues should merge sorted holes into survivors`() {
        val sparse = SurvivorsDomain(0L, 65_664L, longArrayOf(0L, 65_664L))
        val interior = LongArray(512) { (it + 1).toLong() * 128L }

        val restored = sparse.includeInteriorValues(interior)

        assertTrue(restored is SurvivorsDomain)
        assertEquals(514, restored.values.size)
        for (i in 0..513) assertEquals(i.toLong() * 128L, restored.values.valueAt(i))
    }

    @Test
    fun `includeInteriorValues should collapse to contiguous when all gaps close`() {
        val domain = SurvivorsDomain(0L, 4L, longArrayOf(0L, 4L), DomainStorageSettings(bitsetThreshold = 0))

        val restored = domain.includeInteriorValues(longArrayOf(1L, 2L, 3L))

        assertTrue(restored is ContiguousDomain)
        assertEquals(5L, restored.valueCount)
    }

    @Test
    fun `includeInteriorValues should transition to runs when merged gaps form runs`() {
        val domain = SurvivorsDomain(0L, 10_003L, longArrayOf(0L, 3L, 10_000L, 10_003L))

        val restored = domain.includeInteriorValues(longArrayOf(1L, 2L, 10_001L, 10_002L))

        assertTrue(restored is RunsDomain)
        assertEquals(
            listOf(0L, 1L, 2L, 3L, 10_000L, 10_001L, 10_002L, 10_003L),
            (0 until 8).map(restored.values::valueAt),
        )
    }

    @Test
    fun `includeInteriorValues should transition to bitset when merged survivors reach parity`() {
        // Span 3001 needs 47 bitset words (2 * words = 94); merging to 101 scattered survivors crosses into bitset.
        val storage = DomainStorageSettings(bitsetThreshold = 1_024)
        val base = LongArray(80) { i -> if (i == 79) 3_000L else i.toLong() * 2L }
        val baseDomain = intDomainFromSurvivors(base, storage)
        assertTrue(baseDomain is SurvivorsDomain)
        val extra = LongArray(21) { i -> (79 + i).toLong() * 2L }

        val restored = baseDomain.includeInteriorValues(extra)

        assertTrue(restored is BitsetDomain)
        assertEquals(101L, restored.valueCount)
    }

    @Test
    fun `includeInteriorValues should reject unsorted duplicate present and boundary inputs`() {
        val d = SurvivorsDomain(1L, 20L, longArrayOf(1L, 10L, 20L))
        val invalidInputs = listOf(
            longArrayOf(12L, 5L),
            longArrayOf(5L, 5L),
            longArrayOf(5L, 10L),
            longArrayOf(1L, 5L),
            longArrayOf(5L, 20L),
        )
        for (invalid in invalidInputs) {
            assertFailsWith<IllegalArgumentException> { d.includeInteriorValues(invalid) }
        }

        val valid = d.includeInteriorValues(longArrayOf(5L, 12L))
        assertEquals(listOf(1L, 5L, 10L, 12L, 20L), (0 until valid.values.size).map(valid.values::valueAt))
    }
}
