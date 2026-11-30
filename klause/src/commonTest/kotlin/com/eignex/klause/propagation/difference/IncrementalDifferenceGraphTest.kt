package com.eignex.klause.propagation.difference

import com.eignex.klause.propagation.FinitePropagationInterrupted
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class IncrementalDifferenceGraphTest {

    // `target - source <= bound` per triple, in the given order.
    private fun graph(numNodes: Int, vararg edges: Triple<Int, Int, Long>) = IncrementalDifferenceGraph(
        numNodes,
        IntArray(edges.size) { edges[it].first },
        IntArray(edges.size) { edges[it].second },
        LongArray(edges.size) { edges[it].third },
    )

    private fun graphWithHub(numNodes: Int, hubEdges: Set<Int>, vararg edges: Triple<Int, Int, Long>) =
        IncrementalDifferenceGraph(
            numNodes,
            IntArray(edges.size) { edges[it].first },
            IntArray(edges.size) { edges[it].second },
            LongArray(edges.size) { edges[it].third },
            BooleanArray(edges.size) { it in hubEdges },
        )

    @Test
    fun `a per-head search should not travel through a declared range`() {
        // Vertex 2 is the constant node; a search out of 0 must not reach 1 through it.
        val g = graphWithHub(3, setOf(0, 1), Triple(0, 2, 1L), Triple(2, 1, 1L))
        assertNull(g.assertEdge(0))
        assertNull(g.assertEdge(1))
        g.shortestPathsFrom(0, intArrayOf(1))
        assertEquals(IncrementalDifferenceGraph.UNREACHABLE, g.distanceTo(1))
    }

    @Test
    fun `distances through the constant node should still measure that route`() {
        val g = graphWithHub(3, setOf(0, 1), Triple(0, 2, 1L), Triple(2, 1, 1L))
        assertNull(g.assertEdge(0))
        assertNull(g.assertEdge(1))
        g.refreshZeroDistances(2)
        assertEquals(1L, g.distanceToZeroFrom(0))
        assertEquals(1L, g.distanceFromZeroTo(1))
        assertEquals(listOf(0), g.pathToZeroFrom(0).toList())
        assertEquals(listOf(1), g.pathFromZeroTo(1).toList())
    }

    @Test
    fun `an interrupted hub refresh should still report the change on retry`() {
        val g = graph(3, Triple(2, 0, 8L), Triple(2, 0, 3L))
        assertNull(g.assertEdge(0))
        assertTrue(g.refreshZeroDistances(2))
        assertNull(g.assertEdge(1))
        var visits = 0

        assertFailsWith<FinitePropagationInterrupted> {
            g.refreshZeroDistances(2) {
                if (++visits == 4) throw FinitePropagationInterrupted()
            }
        }

        assertTrue(g.refreshZeroDistances(2))
        assertEquals(3L, g.distanceFromZeroTo(0))
    }

    @Test
    fun `the assertion closing a negative cycle should report the full cycle at any length`() {
        val cases = listOf(
            2 to arrayOf(Triple(0, 1, -1L), Triple(1, 0, -1L)),
            3 to arrayOf(Triple(0, 1, 1L), Triple(1, 2, 1L), Triple(2, 0, -3L)),
        )
        for ((numNodes, edges) in cases) {
            val g = graph(numNodes, *edges)
            for (e in 0 until edges.size - 1) assertNull(g.assertEdge(e))
            val cycle = assertNotNull(g.assertEdge(edges.size - 1))
            assertEquals((0 until numNodes).toSet(), cycle.toSet())
        }
    }

    @Test
    fun `a refused edge should be left out of the system`() {
        val g = graph(2, Triple(0, 1, -1L), Triple(1, 0, -1L))
        g.assertEdge(0)
        g.assertEdge(1)
        assertFalse(g.isActive(1))
    }

    @Test
    fun `retracting an edge should make the cycle assertable again`() {
        val g = graph(2, Triple(0, 1, -1L), Triple(1, 0, -1L))
        g.assertEdge(0)
        assertNotNull(g.assertEdge(1))
        g.retract(0)
        assertNull(g.assertEdge(1))
    }

    @Test
    fun `a negative cycle should remain detectable after repeated retractions`() {
        val weight = -(Long.MAX_VALUE / 48L)
        val g = graph(5, Triple(0, 1, weight), Triple(1, 0, weight), Triple(0, 2, weight), Triple(2, 0, weight))
        repeat(48) { i ->
            val edge = i % 2
            assertNull(g.assertEdge(edge))
            g.retract(edge)
        }
        assertNull(g.assertEdge(2))

        val cycle = assertNotNull(g.assertEdge(3))

        assertEquals(setOf(2, 3), cycle.toSet())
    }

    @Test
    fun `an interrupted repair should restore the feasible graph`() {
        val g = graph(4, Triple(1, 2, -4L), Triple(2, 3, -4L), Triple(0, 1, -2L))
        assertNull(g.assertEdge(0))
        assertNull(g.assertEdge(1))
        val before = (0..3).map(g::potentialOf)
        var visits = 0

        assertFailsWith<FinitePropagationInterrupted> {
            g.assertEdge(2) {
                if (++visits == 3) throw FinitePropagationInterrupted()
            }
        }

        assertFalse(g.isActive(2))
        assertEquals(before, (0..3).map(g::potentialOf))
        assertNull(g.assertEdge(2))
    }

    @Test
    fun `a shortest path over negative weights should be measured exactly with its path`() {
        val g = graph(3, Triple(0, 1, -5L), Triple(1, 2, -4L), Triple(0, 2, -2L))
        for (e in 0..2) assertNull(g.assertEdge(e))
        g.shortestPathsFrom(0, intArrayOf(2))
        assertEquals(-9L, g.distanceTo(2))
        assertEquals(setOf(0, 1), g.pathTo(2).toSet())
    }

    @Test
    fun `a retracted edge should carry no distance`() {
        val g = graph(2, Triple(0, 1, 1L))
        g.assertEdge(0)
        g.retract(0)
        g.shortestPathsFrom(0, intArrayOf(1))
        assertEquals(IncrementalDifferenceGraph.UNREACHABLE, g.distanceTo(1))
    }

    @Test
    fun `usable should reflect whether a potential was computed without overflow`() {
        assertFalse(
            graph(2, Triple(0, 1, Long.MAX_VALUE / 2), Triple(1, 0, Long.MAX_VALUE / 2)).usable,
            "a potential over these weights would wrap",
        )
        assertFalse(graph(2, Triple(0, 1, Long.MIN_VALUE)).usable)
        assertTrue(graph(2, Triple(0, 1, 5L)).usable)
    }

    // Vertex 3 lies 20 below vertex 2, so ordering by resulting potential takes the slack route
    // first and settles vertex 4 twice. Ordering by pending decrease takes the tight route first.
    private fun divergentRoutes(): Pair<IncrementalDifferenceGraph, Array<Triple<Int, Int, Long>>> {
        val edges = arrayOf(
            Triple(0, 3, -20L), // sinks vertex 3 far below the others
            Triple(0, 4, -10L),
            Triple(1, 2, 0L), //  the tight route: 1 → 2 → 4
            Triple(1, 3, -16L), // the slack route: 1 → 3 → 4
            Triple(3, 4, 10L),
            Triple(2, 4, -10L),
            Triple(4, 0, 12L),
            Triple(0, 1, -5L), //  asserted last, closing 0 → 1 → 2 → 4 → 0 at weight −3
        )
        return graph(5, *edges) to edges
    }

    @Test
    fun `the repair should follow the tight route settling each vertex at most once`() {
        // The closing vertex is never settled, so one settle per vertex is strictly under the count.
        // Ordering the scan by `π + γ` on this system costs 5 settles over 5 vertices instead of 3.
        val (g, edges) = divergentRoutes()
        for (e in 0..6) assertNull(g.assertEdge(e), "setup edge $e must be consistent")
        val cycle = assertNotNull(g.assertEdge(7))
        assertEquals(setOf(7, 2, 5, 6), cycle.toSet())
        assertEquals(-3L, weightOf(edges, cycle))
        assertTrue(g.settlements < g.numNodes, "settled ${g.settlements} times over ${g.numNodes} vertices")
    }

    private fun weightOf(edges: Array<Triple<Int, Int, Long>>, cycle: IntArray): Long = cycle.sumOf { edges[it].third }
}
