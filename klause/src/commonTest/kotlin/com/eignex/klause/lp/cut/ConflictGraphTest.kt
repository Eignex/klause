package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import kotlin.test.Test
import kotlin.test.assertContentEquals

class ConflictGraphTest {
    @Test
    fun `a wide at most one row forms one clique`() {
        val members = IntArray(16_384) { Lit.make(it, true) }
        val problem = Problem(
            numBoolVars = members.size,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(Cardinality(members, min = 0, max = 1)),
        )

        val groups = ConflictGraph(problem).cliquePartition(members)

        assertContentEquals(IntArray(members.size), groups)
    }

    @Test
    fun `overlapping at most one rows keep repeated and nonconflicting terms apart`() {
        val a = Lit.make(0, true)
        val b = Lit.make(1, true)
        val c = Lit.make(2, true)
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf(
                Cardinality(intArrayOf(a, b), min = 0, max = 1),
                Cardinality(intArrayOf(a, c), min = 0, max = 1),
            ),
        )

        val groups = ConflictGraph(problem).cliquePartition(intArrayOf(a, b, a, c))

        assertContentEquals(intArrayOf(0, 0, 1, 1), groups)
    }

    @Test
    fun `repeated occurrences of a hub can start separate cliques`() {
        val width = 8_192
        val hub = Lit.make(0, true)
        val problem = Problem(
            numBoolVars = width + 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = Array(width) { i ->
                Cardinality(intArrayOf(hub, Lit.make(i + 1, true)), min = 0, max = 1)
            },
        )

        val groups = ConflictGraph(problem).cliquePartition(IntArray(width) { hub })

        assertContentEquals(IntArray(width) { it }, groups)
    }
}
