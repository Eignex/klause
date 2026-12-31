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
    fun `small clauses should count repeated levels once`() {
        val counter = DistinctLevelCounter()
        val cases = listOf(
            intArrayOf(0, 0),
            intArrayOf(3, 9, 3),
            intArrayOf(1, 2, 1, 3),
            intArrayOf(0, 64, 512, 4096),
        )

        for (levels in cases) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] }, levels.contentToString())
        }
    }

    @Test
    fun `shallow clauses should count each level in the low band once`() {
        val literals = IntArray(128) { it }

        assertEquals(64, DistinctLevelCounter().count(literals) { it and 63 })
    }

    @Test
    fun `a deep band should count separately from matching low bits`() {
        val levels = intArrayOf(0, 1, 1480, 1480, 1500, 63, 1535, 0)
        val literals = IntArray(levels.size) { it }

        assertEquals(6, DistinctLevelCounter().count(literals) { levels[it] })
    }

    @Test
    fun `a multi band clause at the scan limit should skip repeated levels`() {
        val limit = LEARNED_LBD_LINEAR_SCAN_LIMIT
        val levels = intArrayOf(0, 64, 128, 128) + IntArray(limit - 1) { (it + 3) * 100 } + 128
        val literals = IntArray(levels.size) { it }

        assertEquals(limit + 2, DistinctLevelCounter().count(literals) { levels[it] })
    }

    @Test
    fun `overflow clauses should count scattered and extreme levels once`() {
        val counter = DistinctLevelCounter()
        val limit = LEARNED_LBD_LINEAR_SCAN_LIMIT
        val cases = listOf(
            IntArray(limit + 3) { it * 100 },
            IntArray(limit * 4) { (it % (limit * 2)) * 100 },
            intArrayOf(Int.MIN_VALUE, -65, -1, 0, Int.MAX_VALUE, Int.MIN_VALUE) + IntArray(limit * 2) { it * 256 },
        )

        for (levels in cases) {
            val literals = IntArray(levels.size) { it }
            assertEquals(levels.toSet().size, counter.count(literals) { levels[it] }, levels.contentToString())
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
