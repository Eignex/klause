package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class ClauseMinimizerTest {

    @Test
    fun `redundancy should follow the reason graph of each conflict`() {
        val state = PropagationState(Problem(3, 0, emptyArray(), emptyList()), Assumptions.None)
        var reason: IntArray? = intArrayOf(Lit.make(2, false))
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 3

            override fun levelOf(v: Int): Int = when (v) {
                0 -> 1
                1 -> 2
                else -> 0
            }

            override fun antecedentsOf(v: Int): IntArray? = if (v == 0) reason else null
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList().also {
            it.add(Lit.make(0, false))
            it.add(Lit.make(1, false))
        }
        assertContentEquals(intArrayOf(Lit.make(1, false)), minimizer.reduce(learned, 2).toIntArray())

        reason = null

        assertContentEquals(learned.toIntArray(), minimizer.reduce(learned, 2).toIntArray())
        reason = intArrayOf(Lit.make(2, false))
        assertContentEquals(intArrayOf(Lit.make(1, false)), minimizer.reduce(learned, 2).toIntArray())
    }

    @Test
    fun `abstract level mask should prune antecedents at levels absent from the clause`() {
        val state = PropagationState(Problem(4, 0, emptyArray(), emptyList()), Assumptions.None)
        var absentLevelQueries = 0
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 4

            override fun levelOf(v: Int): Int = when (v) {
                0 -> 1
                1 -> 3
                2 -> 2
                else -> 2
            }

            override fun antecedentsOf(v: Int): IntArray? = when (v) {
                0 -> intArrayOf(Lit.make(2, false))
                2 -> {
                    absentLevelQueries++
                    intArrayOf(Lit.make(3, false))
                }
                else -> null
            }
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList().also {
            it.add(Lit.make(0, false))
            it.add(Lit.make(1, false))
        }

        val reduced = minimizer.reduce(learned, 3).toIntArray()

        assertContentEquals(learned.toIntArray(), reduced)
        assertEquals(0, absentLevelQueries)
    }
}
