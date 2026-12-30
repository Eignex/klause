package com.eignex.klause.ir.intdomain

import com.eignex.klause.config.DEFAULT_BITSET_THRESHOLD
import com.eignex.klause.ir.includeInteriorValues
import com.eignex.klause.ir.values
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class RunsDomainTest {
    @Test
    fun `upper bounds inside runs and gaps should preserve the earlier runs`() {
        val domain = RunsDomain(1, 100_001, longArrayOf(1, 3, 50_000, 50_004, 100_000, 100_001))
        val cut = domain.withMaxAtMost(50_002)
        val gap = domain.withMaxAtMost(99_999)

        assertEquals(50_002L, cut.max)
        assertEquals(50_004L, gap.max)
        assertEquals(6L, cut.valueCount)
        assertEquals(8L, gap.valueCount)
        assertFalse(4 in cut)
        assertFalse(4 in gap)
    }

    @Test
    fun `restoring either side of a gap should leave the remaining hole intact`() {
        val domain = RunsDomain(0, 100_000, longArrayOf(0, 10, 14, 100_000))

        val restored = domain.includeInteriorValue(13).includeInteriorValue(11)

        assertTrue(11 in restored)
        assertFalse(12 in restored)
        assertTrue(13 in restored)
        assertEquals(1L, restored.holeCount)
    }

    @Test
    fun `interior restoration should retain runs at signed word endpoints`() {
        val domain = intDomainFromSurvivors(
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, Long.MAX_VALUE - 1, Long.MAX_VALUE),
        )

        val restored = domain.includeInteriorValue(0)

        assertEquals(
            listOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, 0, Long.MAX_VALUE - 1, Long.MAX_VALUE),
            (0 until restored.values.size).map { restored.values.valueAt(it) },
        )
    }

    @Test
    fun `holeCount should saturate across signed word gaps`() {
        val values = longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, Long.MAX_VALUE - 1, Long.MAX_VALUE)
        val domain = intDomainFromSurvivors(values)

        assertEquals(Long.MAX_VALUE, domain.holeCount)
    }

    @Test
    fun `value iteration should stop at the maximum signed word`() {
        val values = longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, Long.MAX_VALUE - 1, Long.MAX_VALUE)
        val domain = intDomainFromSurvivors(values)
        val seen = mutableListOf<Long>()

        domain.values.forEach { seen.add(it) }

        assertEquals(values.toList(), seen)
    }

    @Test
    fun `holeCount should stay exact when size saturates on a wide span`() {
        val d = ContiguousDomain(0, 5_000_000_000L).excludeValue(2_500_000_000L)
        assertTrue(d is RunsDomain)
        assertEquals(Int.MAX_VALUE, d.size)
        assertEquals(1L, d.holeCount)
    }

    @Test
    fun `lower and higher should cross a hole when size saturates`() {
        val d = ContiguousDomain(0, 5_000_000_000L).excludeValue(2_500_000_000L)
        assertEquals(2_499_999_999L, d.lower(2_500_000_001L))
        assertEquals(2_500_000_001L, d.higher(2_499_999_999L))
        assertEquals(2_499_999_999L, d.clamp(2_500_000_000L))
    }

    @Test
    fun `the interval-run rep should stack excludes and includes`() {
        var d = ContiguousDomain(0, 100_000).excludeValue(50_000).excludeValue(25_000).excludeValue(75_000)
        assertTrue(d is RunsDomain)
        assertEquals(99_998, d.size)
        assertTrue(50_000 !in d)
        assertTrue(25_000 !in d)
        d = d.includeInteriorValue(50_000)
        assertTrue(50_000 in d)
        assertTrue(25_000 !in d)
        assertEquals(99_999, d.values.size)
        d = d.excludeValue(25_001)
        assertTrue(25_001 !in d)
        d = d.includeInteriorValue(25_001)
        assertTrue(25_001 in d)
        assertTrue(25_000 !in d)
    }

    @Test
    fun `includeInteriorValue should bridge adjacent runs into a contiguous domain`() {
        val wide = ContiguousDomain(0, (DEFAULT_BITSET_THRESHOLD + 20).toLong()).excludeValue(100)
        val restored = wide.includeInteriorValue(100)
        assertTrue(restored is ContiguousDomain)
        assertTrue(100 in restored)
    }

    @Test
    fun `withMinAtLeast should skip holes at the lower bound`() {
        val d = ContiguousDomain(0, (DEFAULT_BITSET_THRESHOLD + 20).toLong()).excludeValue(10).excludeValue(11)
        val tightened = d.withMinAtLeast(10)
        assertEquals(12, tightened.min)
    }

    @Test
    fun `forEachHoleInRange should report only holes inside the given slice`() {
        val d = ContiguousDomain(0, (DEFAULT_BITSET_THRESHOLD + 20).toLong()).excludeValue(100).excludeValue(150)
        val holes = mutableListOf<Long>()
        d.forEachHoleInRange(90, 120) { holes.add(it) }
        assertEquals(listOf(100L), holes)
    }

    @Test
    fun `includeInteriorValues should merge consecutive holes across runs into contiguous`() {
        val holes = longArrayOf(100L, 101L, 102L, 500L, 9_000L, 9_001L)
        val carved = ContiguousDomain(0L, 10_000L).excludeValues(holes)!!
        assertTrue(carved is RunsDomain)

        val restored = carved.includeInteriorValues(holes)

        assertTrue(restored is ContiguousDomain)
        assertEquals(ContiguousDomain(0L, 10_000L), restored)
    }

    @Test
    fun `includeInteriorValues should keep unmentioned holes and transition to survivors`() {
        val domain = RunsDomain(0L, 10_001L, longArrayOf(0L, 1L, 10_000L, 10_001L))

        val restored = domain.includeInteriorValues(longArrayOf(3_000L, 6_000L))

        assertTrue(restored is SurvivorsDomain)
        assertEquals(
            listOf(0L, 1L, 3_000L, 6_000L, 10_000L, 10_001L),
            (0 until restored.values.size).map(restored.values::valueAt),
        )
        assertFalse(4_000L in restored)
    }

    @Test
    fun `includeInteriorValues should reject unsorted duplicate present and boundary inputs`() {
        val domain = RunsDomain(0L, 10_000L, longArrayOf(0L, 10L, 20L, 10_000L))

        assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(longArrayOf(15L, 12L)) }
        assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(longArrayOf(12L, 12L)) }
        assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(longArrayOf(10L, 15L)) }
        assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(longArrayOf(0L, 15L)) }
        assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(longArrayOf(15L, 10_000L)) }

        val valid = domain.includeInteriorValues(longArrayOf(12L, 15L))
        assertTrue(12L in valid && 15L in valid && 13L !in valid)
    }
}
