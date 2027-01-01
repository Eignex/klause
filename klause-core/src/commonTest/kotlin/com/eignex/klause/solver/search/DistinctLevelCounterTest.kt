package com.eignex.klause.solver.search

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class DistinctLevelCounterTest {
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
}
