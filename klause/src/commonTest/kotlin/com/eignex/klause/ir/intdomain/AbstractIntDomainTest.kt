package com.eignex.klause.ir.intdomain

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntDomain
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class AbstractIntDomainTest {
    @Test
    fun `equals should distinguish sparse sets with saturated hole counts`() {
        val a = intDomainFromSurvivors(
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, Long.MAX_VALUE - 1, Long.MAX_VALUE),
        )
        val b = intDomainFromSurvivors(
            longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE + 1, 0, Long.MAX_VALUE - 1, Long.MAX_VALUE),
        )

        assertTrue(a != b)
        assertTrue(b != a)
    }

    @Test
    fun `domain narrowing should use its captured bitset threshold`() {
        val small = IntDomain(0, 100, DomainStorageSettings(8))
        val large = IntDomain(0, 100, DomainStorageSettings(128))
        val saved = KlauseConfig.current
        try {
            KlauseConfig.current = KlauseConfig.DEFAULT.copy(bitsetThreshold = 1)

            assertIs<RunsDomain>(small.excludeValue(50))
            assertIs<BitsetDomain>(large.excludeValue(50))
            assertEquals(small.excludeValue(50), large.excludeValue(50))
        } finally {
            KlauseConfig.current = saved
        }
    }

    @Test
    fun `domain restoration should keep the storage policy through representation changes`() {
        val domain = IntDomain(0, 100, DomainStorageSettings(8)).excludeValue(50)

        val restored = domain.includeInteriorValue(50)
        val narrowed = restored.withMaxAtMost(90).excludeValues(longArrayOf(20, 30))

        assertIs<RunsDomain>(narrowed)
        assertEquals(0L, narrowed.min)
        assertEquals(90L, narrowed.max)
        assertTrue(50L in narrowed)
    }

    @Test
    fun `excludeValues with no present value should be identity`() {
        val d = ContiguousDomain(1, 5).excludeValue(3)
        assertTrue(d.excludeValues(longArrayOf(-1, 0, 3, 6, 9)) === d)
    }

    @Test
    fun `excludeValues should return null when all values are removed`() {
        val d = ContiguousDomain(3, 5)
        assertEquals(null, d.excludeValues(longArrayOf(3, 4, 5)))
    }

    @Test
    fun `equals should compare by value set across representations`() {
        val a = ContiguousDomain(0, 10).excludeValue(5)
        val b = SurvivorsDomain(0, 10, longArrayOf(0, 1, 2, 3, 4, 6, 7, 8, 9, 10))
        assertEquals(a, b)
        assertEquals(a.hashCode(), b.hashCode())
    }

    @Test
    fun `equals should respect holes`() {
        val a = ContiguousDomain(1, 5).excludeValue(3)
        val b = ContiguousDomain(1, 5).excludeValue(3)
        val c = ContiguousDomain(1, 5).excludeValue(4)
        val d = ContiguousDomain(1, 5)
        assertEquals(a, b)
        assertTrue(a != c)
        assertTrue(a != d)
    }

    @Test
    fun `equals and hashCode should stay span-independent on non-enumerable domains`() {
        val a = ContiguousDomain(0, 5_000_000_000L).excludeValue(2_500_000_000L)
        val b = ContiguousDomain(0, 5_000_000_000L).excludeValue(2_500_000_000L)
        val c = ContiguousDomain(0, 5_000_000_000L).excludeValue(2_500_000_001L)
        assertEquals(a, b)
        assertEquals(a.hashCode(), b.hashCode())
        assertTrue(a != c)
        assertTrue(a != ContiguousDomain(0, 5_000_000_000L))
    }

    @Test
    fun `equals and hashCode should compare huge-gap runs and wide ranges without enumerating values`() {
        val runsA = RunsDomain(
            0L,
            1_000_000_000_000_001L,
            longArrayOf(0L, 3_000_000_000L, 1_000_000_000_000_000L, 1_000_000_000_000_001L),
        )
        val runsB = RunsDomain(
            0L,
            1_000_000_000_000_001L,
            longArrayOf(0L, 3_000_000_000L, 1_000_000_000_000_000L, 1_000_000_000_000_001L),
        )
        val runsC = RunsDomain(
            0L,
            1_000_000_000_000_001L,
            longArrayOf(0L, 3_000_000_001L, 1_000_000_000_000_000L, 1_000_000_000_000_001L),
        )
        val wideA = ContiguousDomain(0L, 1_000_000_000L)
        val wideB = ContiguousDomain(0L, 1_000_000_000L)

        assertEquals(runsA, runsB)
        assertEquals(runsA.hashCode(), runsB.hashCode())
        assertTrue(runsA != runsC)
        assertEquals(wideA, wideB)
        assertEquals(wideA.hashCode(), wideB.hashCode())
    }

    @Test
    fun `hashCode and equals should agree across multi-word bitset runs and survivors representations`() {
        val values = longArrayOf(0L, 1L, 62L, 63L, 64L, 65L, 127L, 128L, 130L)
        val bitset = intDomainFromSurvivors(values, DomainStorageSettings(bitsetThreshold = 256))
        val runs = intDomainFromSurvivors(values, DomainStorageSettings(bitsetThreshold = 0))
        val survivors = SurvivorsDomain(0L, 130L, values)

        assertIs<BitsetDomain>(bitset)
        assertIs<RunsDomain>(runs)
        assertEquals<IntDomain>(bitset, runs)
        assertEquals<IntDomain>(runs, bitset)
        assertEquals<IntDomain>(bitset, survivors)
        assertEquals<IntDomain>(runs, survivors)
        assertEquals(bitset.hashCode(), runs.hashCode())
        assertEquals(bitset.hashCode(), survivors.hashCode())
    }
}
