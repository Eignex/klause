package com.eignex.klause.solver.plan

import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ComponentIndicesTest {
    @Test
    fun `range traverses primitives and checks bounds without array storage`() {
        val indices = ComponentIndices.range(5)
        val visited = IntArrayList()
        indices.forEachValue(visited::add)

        assertTrue(indices.isContiguous)
        assertEquals(0, indices.rangeStart)
        assertEquals(5, indices.rangeEndExclusive)
        assertEquals(listOf(0, 1, 2, 3, 4), List(visited.size) { visited[it] })
        assertTrue(indices.allInRange(5))
        assertFalse(indices.allInRange(4))
        assertTrue(indices.containsValue(0))
        assertTrue(indices.containsValue(4))
        assertFalse(indices.containsValue(-1))
        assertFalse(indices.containsValue(5))
    }

    @Test
    fun `snapshot collapses contiguous runs and preserves non-contiguous order`() {
        val run = ComponentIndices.snapshot(listOf(2, 3, 4))
        assertTrue(run.isContiguous)
        assertEquals(2, run.rangeStart)
        assertEquals(5, run.rangeEndExclusive)
        assertTrue(run.allInRange(5))
        assertFalse(run.allInRange(4))
        assertTrue(run.containsValue(3))
        assertFalse(run.containsValue(1))
        assertSame(run, ComponentIndices.snapshot(run))

        val sorted = ComponentIndices.snapshot(listOf(1, 4, 7))
        assertFalse(sorted.isContiguous)
        assertTrue(sorted.containsValue(4))
        assertFalse(sorted.containsValue(3))
        assertTrue(sorted.allInRange(8))
        assertFalse(sorted.allInRange(7))

        val unsorted = ComponentIndices.snapshot(listOf(4, 1, 7))
        assertFalse(unsorted.isContiguous)
        assertTrue(unsorted.containsValue(1))
        assertTrue(unsorted.containsValue(7))
        assertFalse(unsorted.containsValue(2))
    }

    @Test
    fun `snapshot keeps negative and max-int boundary indices non-contiguous`() {
        val negative = ComponentIndices.snapshot(listOf(-1, 0))
        assertFalse(negative.isContiguous)
        assertFalse(negative.allInRange(2))
        assertTrue(negative.containsValue(-1))

        val boundary = ComponentIndices.snapshot(listOf(Int.MAX_VALUE))
        assertFalse(boundary.isContiguous)
        assertFalse(boundary.allInRange(Int.MAX_VALUE))
        assertTrue(boundary.containsValue(Int.MAX_VALUE))

        val duplicate = ComponentIndices.snapshot(listOf(0, 0))
        assertFalse(duplicate.isContiguous)
        assertEquals(listOf(0, 0), duplicate)
    }

    @Test
    fun `select collapses contiguous runs and retains sparse selections`() {
        val empty = ComponentIndices.select(4) { false }
        assertTrue(empty.isEmpty())
        assertTrue(empty.isContiguous)
        assertTrue(empty.allInRange(0))
        assertFalse(empty.containsValue(0))

        val slice = ComponentIndices.select(6) { it in 2..4 }
        assertTrue(slice.isContiguous)
        assertEquals(listOf(2, 3, 4), slice)

        val sparse = ComponentIndices.select(6) { it % 2 == 0 }
        assertFalse(sparse.isContiguous)
        assertEquals(listOf(0, 2, 4), sparse)
        assertTrue(sparse.containsValue(2))
        assertFalse(sparse.containsValue(3))
    }
}
