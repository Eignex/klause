package com.eignex.klause.arithmetic.difference

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class DifferenceGraphTest {
    private fun graph(numVars: Int, vararg edges: Triple<Int, Int, Long>): DifferenceGraph {
        val g = DifferenceGraph(numVars)
        for ((y, x, c) in edges) g.addEdge(y, x, c)
        return g
    }

    @Test
    fun `shortest paths should preserve reachability and direction`() {
        val g = graph(
            4,
            Triple(0, 1, 7L),
            Triple(1, 2, -2L),
            Triple(3, 0, -4L),
        )

        val forward = g.shortestPaths(0)
        val reverse = g.shortestPaths(0, reversed = true)

        assertTrue(forward is ShortestPaths.Found)
        assertTrue(reverse is ShortestPaths.Found)
        assertEquals(5L, forward.values[2])
        assertTrue(forward.reachable[2])
        assertEquals(-4L, reverse.values[3])
        assertTrue(reverse.reachable[3])
        assertTrue(!forward.reachable[3])
    }

    @Test
    fun `overflow should abandon one shortest path without inventing a bound`() {
        val g = graph(3, Triple(0, 1, Long.MAX_VALUE), Triple(1, 2, 1L))

        val paths = g.shortestPaths(0)

        assertTrue(paths is ShortestPaths.Found)
        assertTrue(paths.reachable[1])
        assertEquals(Long.MAX_VALUE, paths.values[1])
        assertTrue(!paths.reachable[2])
    }

    @Test
    fun `shortest paths should report only a reachable negative cycle`() {
        val reachable = graph(3, Triple(0, 1, 0L), Triple(1, 2, -1L), Triple(2, 1, 0L))
        val disconnected = graph(4, Triple(0, 1, 0L), Triple(2, 3, -1L), Triple(3, 2, 0L))

        assertEquals(ShortestPaths.Infeasible, reachable.shortestPaths(0))
        assertTrue(disconnected.shortestPaths(0) is ShortestPaths.Found)
    }

    @Test
    fun `budget spent partway through one pass should be noticed inside it`() {
        // A per-pass poll could not land inside a pass over this many edges.
        val wide = DifferenceGraph(2)
        repeat(50_000) { wide.addEdge(0, 1, 1L) }
        var polls = 0

        val result = wide.shortestPaths(0, cancelled = { polls++ >= 2 })

        assertEquals(ShortestPaths.Abandoned, result)
        assertTrue(polls < 50_000)
        assertTrue(polls > 2)
    }
}
