package com.eignex.klause.ir.intdomain

import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntDomain
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class AbstractIntDomainTest {
    @Test
    fun `batch restoration should require strictly increasing interior values`() {
        val domains = listOf(
            RunsDomain(0, 200, longArrayOf(0, 10, 20, 200)),
            SurvivorsDomain(0, 200, longArrayOf(0, 10, 200)),
            IntDomain(0, 200).excludeValues(longArrayOf(12, 13, 15))!!,
            IntDomain(0, 30).excludeValues(longArrayOf(12, 13, 15))!!,
        )
        for (domain in domains) {
            val invalid = listOf(
                longArrayOf(15, 12), longArrayOf(12, 12), longArrayOf(0, 15), longArrayOf(12, domain.max),
            )
            for (values in invalid) assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(values) }
            if (domain !is BitsetDomain) {
                assertFailsWith<IllegalArgumentException> { domain.includeInteriorValues(longArrayOf(10, 15)) }
            }

            val restored = domain.includeInteriorValues(longArrayOf(12, 15))

            assertTrue(12L in restored && 15L in restored && 13L !in restored)
        }
    }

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
    fun `excludeValues should return null when all values are removed`() {
        val d = ContiguousDomain(3, 5)
        assertEquals(null, d.excludeValues(longArrayOf(3, 4, 5)))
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
