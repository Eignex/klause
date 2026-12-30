package com.eignex.klause.arithmetic.difference

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DifferencePathsTest {
    @Test
    fun `reconstructing a short path fits a short grant on a large graph`() {
        val nodeCount = 4096
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ofLong(-2L)),
            RealDifferenceEdge(1, 2, BigFraction.ofLong(-3L)),
            RealDifferenceEdge(2, 0, BigFraction.ofLong(4L)),
        )
        val fragment = RealDifferenceFragment(edges, extraNodes = IntArray(nodeCount) { it })
        val engine = assertNotNull(
            DifferenceEngine.create(fragment, fragment.longScale(), ExecutionControl.Never),
        )
        assertTrue(engine.numNodes >= nodeCount)
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(0, 0, ExecutionControl.Never))
        assertIs<DifferenceActivation.Consistent>(engine.activateEdge(1, 0, ExecutionControl.Never))
        val paths = DifferencePathScratch(engine.numNodes)
        val open = IntArrayList().apply { add(2) }
        val violated = IntArrayList()
        assertEquals(
            DifferencePathCompletion.Completed,
            engine.shortestPathsForOpenBucket(engine.target[2], open, violated, paths, ExecutionControl.Never),
        )
        val expected = assertNotNull(paths.pathTo(engine.source[2], engine.source))

        var work = 0L
        val grant = ExecutionControl(Cancellation { work >= 64L }, WorkMeter { work += it })
        val reconstructed = assertNotNull(paths.pathTo(engine.source[2], engine.source, grant))

        assertContentEquals(expected, reconstructed)
        assertTrue(work < 64L)
    }

    @Test
    fun `path reconstruction stops when traversed edges exceed the grant`() {
        val length = 64
        val edges = buildList {
            for (i in 0 until length) {
                add(RealDifferenceEdge(i, i + 1, BigFraction.ofLong(-1L)))
            }
            add(RealDifferenceEdge(length, 0, BigFraction.ofLong(length.toLong() - 1L)))
        }
        val fragment = RealDifferenceFragment(edges)
        val engine = assertNotNull(
            DifferenceEngine.create(fragment, fragment.longScale(), ExecutionControl.Never),
        )
        for (i in 0 until length) {
            assertIs<DifferenceActivation.Consistent>(engine.activateEdge(i, 0, ExecutionControl.Never))
        }
        val paths = DifferencePathScratch(engine.numNodes)
        val open = IntArrayList().apply { add(length) }
        val violated = IntArrayList()
        assertEquals(
            DifferencePathCompletion.Completed,
            engine.shortestPathsForOpenBucket(engine.target[length], open, violated, paths, ExecutionControl.Never),
        )
        var work = 0L
        val shortGrant = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })

        assertNull(paths.pathTo(engine.source[length], engine.source, shortGrant))
        assertTrue(work >= 16L)
    }
}
