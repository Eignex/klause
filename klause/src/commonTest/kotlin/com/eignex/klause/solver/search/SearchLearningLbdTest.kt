package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SearchLearningLbdTest {
    @Test
    fun `empty and unit clauses should return exact scores without querying levels`() {
        val counter = DistinctLevelCounter()
        var calls = 0
        val lookup = LiteralLevelLookup {
            calls++
            it
        }

        assertEquals(0, counter.count(IntArray(0), lookup))
        assertEquals(1, counter.count(intArrayOf(7), lookup))
        assertEquals(0, calls)
    }

    @Test
    fun `small clauses up to four literals should match distinct level count across all partitions`() {
        val counter = DistinctLevelCounter()
        val cases = listOf(
            intArrayOf(0, 0),
            intArrayOf(0, 5),
            intArrayOf(120, 120),
            intArrayOf(120, 900),
            intArrayOf(3, 3, 3),
            intArrayOf(3, 3, 9),
            intArrayOf(3, 9, 3),
            intArrayOf(9, 3, 3),
            intArrayOf(3, 9, 15),
            intArrayOf(1, 1, 1, 1),
            intArrayOf(1, 1, 1, 2),
            intArrayOf(1, 1, 2, 1),
            intArrayOf(1, 1, 2, 2),
            intArrayOf(1, 1, 2, 3),
            intArrayOf(1, 2, 1, 1),
            intArrayOf(1, 2, 1, 2),
            intArrayOf(1, 2, 1, 3),
            intArrayOf(1, 2, 2, 1),
            intArrayOf(1, 2, 2, 2),
            intArrayOf(1, 2, 2, 3),
            intArrayOf(1, 2, 3, 1),
            intArrayOf(1, 2, 3, 2),
            intArrayOf(1, 2, 3, 3),
            intArrayOf(1, 2, 3, 4),
            intArrayOf(0, 64, 512, 4096),
        )

        for (levels in cases) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] })
        }
    }

    @Test
    fun `shallow clauses within zero to sixty three should match distinct level count`() {
        val counter = DistinctLevelCounter()
        val cases = listOf(
            intArrayOf(0, 0, 0, 0, 0),
            intArrayOf(0, 1, 2, 3, 63),
            intArrayOf(63, 0, 31, 32, 63, 0, 15, 16),
            IntArray(64) { it },
            IntArray(128) { it and 63 },
        )

        for (levels in cases) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] })
        }
    }

    @Test
    fun `two band deep clauses should count low and aligned deep bands independently`() {
        val counter = DistinctLevelCounter()
        val cases = listOf(
            intArrayOf(0, 63, 64, 127, 64, 0),
            intArrayOf(1480, 1485, 1490, 1485, 1535, 1472),
            intArrayOf(0, 1, 1480, 1480, 1500, 63, 1535, 0),
            intArrayOf(5000, 5000, 5000, 5000, 5000),
        )

        for (levels in cases) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] })
        }
    }

    @Test
    fun `multi band clauses up to linear scan limit should deduplicate consecutive and scattered levels`() {
        val counter = DistinctLevelCounter()
        val exactLimit = IntArray(LEARNED_LBD_LINEAR_SCAN_LIMIT + 4) { i ->
            when (i) {
                0 -> 0
                1 -> 64
                2 -> 128
                3 -> 128
                else -> (i - 1) * 100
            }
        }
        val boundaryLast = IntArray(LEARNED_LBD_LINEAR_SCAN_LIMIT + 3) { i ->
            when (i) {
                0 -> 0
                1 -> 64
                else -> (i + 1) * 100
            }
        }
        val scatteredDuplicates = intArrayOf(
            0, 100, 300, 600, 300, 900, 600, 100, 0, 1200, 1200, 300, 1500, 63, 127,
        )

        for (levels in listOf(exactLimit, boundaryLast, scatteredDuplicates)) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] })
        }
    }

    @Test
    fun `wide multi band clauses overflowing linear scan should match exact distinct level count`() {
        val counter = DistinctLevelCounter()
        val overflowCount = LEARNED_LBD_LINEAR_SCAN_LIMIT * 4
        val wideUnique = IntArray(overflowCount) { it * 100 }
        val wideWithDuplicates = IntArray(overflowCount * 2) { i ->
            when (i % 5) {
                0 -> i % 64
                1 -> 1024 + (i % 64)
                else -> ((overflowCount - (i % overflowCount)) + 3) * 100
            }
        }
        val extremeLevels = intArrayOf(
            Int.MIN_VALUE,
            Int.MIN_VALUE + 63,
            -65,
            -64,
            -1,
            0,
            63,
            64,
            127,
            128,
            Int.MAX_VALUE - 63,
            Int.MAX_VALUE,
            Int.MIN_VALUE,
            Int.MAX_VALUE,
            -1,
            0,
            256,
            512,
            768,
            1024,
            1280,
            1536,
            1792,
            2048,
            2304,
            2560,
            2816,
            3072,
            3328,
            3584,
            3840,
            4096,
            4352,
            4608,
            4864,
        )

        for (levels in listOf(wideUnique, wideWithDuplicates, extremeLevels)) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] })
        }
    }

    @Test
    fun `level lookup should read every literal once in order across all scoring paths`() {
        val counter = DistinctLevelCounter()
        val paths = listOf(
            intArrayOf(1, 2),
            intArrayOf(1, 2, 3),
            intArrayOf(1, 2, 3, 4),
            intArrayOf(0, 1, 2, 3, 4, 5),
            intArrayOf(0, 100, 101, 102, 103, 0),
            intArrayOf(0, 100, 300, 600, 900, 300, 1200),
            IntArray(LEARNED_LBD_LINEAR_SCAN_LIMIT + 10) { it * 100 },
        )

        for (levels in paths) {
            val literals = IntArray(levels.size) { (it + 10) * 2 }
            val visited = ArrayList<Int>(literals.size)
            val lbd = counter.count(literals) { lit ->
                visited.add(lit)
                levels[(lit / 2) - 10]
            }
            assertEquals(levels.toSet().size, lbd)
            assertContentEquals(literals, visited.toIntArray())
        }
    }

    @Test
    fun `reusing and releasing counter across wide and narrow clauses should preserve exact scores`() {
        val counter = DistinctLevelCounter()
        val wide = IntArray(LEARNED_LBD_LINEAR_SCAN_LIMIT * 3) { it * 128 }
        val narrow = intArrayOf(0, 200, 400, 600, 400, 800)

        assertEquals(wide.toSet().size, counter.count(IntArray(wide.size) { it }) { wide[it] })
        assertEquals(narrow.toSet().size, counter.count(IntArray(narrow.size) { it }) { narrow[it] })

        counter.release()

        assertEquals(narrow.toSet().size, counter.count(IntArray(narrow.size) { it }) { narrow[it] })
        assertEquals(wide.toSet().size, counter.count(IntArray(wide.size) { it }) { wide[it] })
    }

    @Test
    fun `learned clauses with more than three literals at deep levels should classify glue accurately`() {
        val session = SearchSession(emptyList())
        // Imply vars 100, 101 at level 70 (from var 69) and var 102 at level 75 (from var 74).
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(69 * 2, 100 * 2))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(69 * 2, 101 * 2))))
        assertIs<ComponentResult.Consistent>(session.addLemma(SearchExplanation(intArrayOf(74 * 2, 102 * 2))))
        assertIs<ComponentResult.Consistent>(session.propagate())
        for (i in 0 until 80) {
            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(i * 2 + 1)))
        }
        val glueBefore = session.glueClauseCount

        // Five distinct literals spanning only levels 70 and 75 must be classified as glue (LBD 2).
        session.learn(SearchExplanation(intArrayOf(69 * 2, 100 * 2 + 1, 101 * 2 + 1, 74 * 2, 102 * 2 + 1)))
        // Five distinct literals spanning five deep levels must not be classified as glue (LBD 5).
        session.learn(SearchExplanation(intArrayOf(64 * 2, 68 * 2, 72 * 2, 76 * 2, 79 * 2)))

        assertEquals(glueBefore + 1L, session.glueClauseCount)
    }
}
