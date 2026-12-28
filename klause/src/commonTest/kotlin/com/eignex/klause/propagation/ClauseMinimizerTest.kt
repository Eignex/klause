package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertContentEquals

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
    fun `literals depending on levels absent from the clause should not be minimized away`() {
        val state = PropagationState(Problem(5, 0, emptyArray(), emptyList()), Assumptions.None)
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 5

            override fun levelOf(v: Int): Int = when (v) {
                0 -> 1
                1 -> 3
                2 -> 2
                3 -> 2
                else -> 1
            }

            override fun antecedentsOf(v: Int): IntArray? = when (v) {
                0 -> intArrayOf(Lit.make(2, false))
                2 -> intArrayOf(Lit.make(3, false))
                4 -> intArrayOf(Lit.make(0, false))
                else -> null
            }
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList().also {
            it.add(Lit.make(0, false))
            it.add(Lit.make(4, false))
            it.add(Lit.make(1, false))
        }

        val reduced = minimizer.reduce(learned, 3).toIntArray()

        assertContentEquals(intArrayOf(Lit.make(0, false), Lit.make(1, false)), reduced)
    }

    @Test
    fun `cyclic antecedent graphs should keep literals and leave marks clean for the next conflict`() {
        val state = PropagationState(Problem(4, 0, emptyArray(), emptyList()), Assumptions.None)
        var cyclic = true
        val graph = object : ReasonGraph {
            override fun universeSize(): Int = 4

            override fun levelOf(v: Int): Int = when (v) {
                0, 1 -> 1
                2 -> 2
                else -> 0
            }

            override fun antecedentsOf(v: Int): IntArray? = when {
                cyclic && v == 0 -> intArrayOf(Lit.make(1, false))
                cyclic && v == 1 -> intArrayOf(Lit.make(0, false))
                !cyclic && v == 0 -> intArrayOf(Lit.make(3, false))
                else -> null
            }
        }
        val minimizer = ClauseMinimizer(state, graph)
        val learned = IntArrayList().also {
            it.add(Lit.make(0, false))
            it.add(Lit.make(2, false))
        }

        assertContentEquals(
            intArrayOf(Lit.make(0, false), Lit.make(2, false)),
            minimizer.reduce(learned, 2).toIntArray(),
        )
        cyclic = false
        assertContentEquals(intArrayOf(Lit.make(2, false)), minimizer.reduce(learned, 2).toIntArray())
    }
}
