package com.eignex.klause.solver.plan

import com.eignex.util.collections.IntArrayList
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ComponentIndicesTest {
    @Test
    fun `range traverses primitive indices in order`() {
        val indices = ComponentIndices.range(5)
        val visited = IntArrayList()

        indices.forEachValue(visited::add)

        assertEquals(listOf(0, 1, 2, 3, 4), List(visited.size) { visited[it] })
    }

    @Test
    fun `range checks whether all indices fall within a bound`() {
        val indices = ComponentIndices.range(5)

        assertTrue(indices.allInRange(5))
        assertFalse(indices.allInRange(4))
    }

    @Test
    fun `range membership accepts elements in the run and rejects values outside`() {
        val indices = ComponentIndices.range(5)

        assertTrue(indices.containsValue(0))
        assertTrue(indices.containsValue(4))
        assertFalse(indices.containsValue(-1))
        assertFalse(indices.containsValue(5))
    }

    @Test
    fun `snapshot reuses an existing ComponentIndices instance`() {
        val run = ComponentIndices.snapshot(listOf(2, 3, 4))

        assertSame(run, ComponentIndices.snapshot(run))
    }

    @Test
    fun `snapshot collapses a contiguous list into a contiguous run`() {
        val run = ComponentIndices.snapshot(listOf(2, 3, 4))

        assertTrue(run.isContiguous)
        assertEquals(2, run.rangeStart)
        assertEquals(5, run.rangeEndExclusive)
        assertEquals(listOf(2, 3, 4), run)
    }

    @Test
    fun `snapshot checks range bounds on a contiguous run`() {
        val run = ComponentIndices.snapshot(listOf(2, 3, 4))

        assertTrue(run.allInRange(5))
        assertFalse(run.allInRange(4))
    }

    @Test
    fun `snapshot checks membership on a contiguous run`() {
        val run = ComponentIndices.snapshot(listOf(2, 3, 4))

        assertTrue(run.containsValue(3))
        assertFalse(run.containsValue(1))
        assertFalse(run.containsValue(5))
    }

    @Test
    fun `snapshot checks membership on sorted non-contiguous indices`() {
        val sorted = ComponentIndices.snapshot(listOf(1, 4, 7))

        assertTrue(sorted.containsValue(4))
        assertFalse(sorted.containsValue(3))
    }

    @Test
    fun `snapshot checks range bounds on non-contiguous indices`() {
        val sorted = ComponentIndices.snapshot(listOf(1, 4, 7))

        assertTrue(sorted.allInRange(8))
        assertFalse(sorted.allInRange(7))
    }

    @Test
    fun `snapshot checks membership on unsorted non-contiguous indices`() {
        val unsorted = ComponentIndices.snapshot(listOf(4, 1, 7))

        assertTrue(unsorted.containsValue(1))
        assertTrue(unsorted.containsValue(7))
        assertFalse(unsorted.containsValue(2))
    }

    @Test
    fun `snapshot rejects negative indices as outside non-negative bounds`() {
        val negative = ComponentIndices.snapshot(listOf(-1, 0))

        assertFalse(negative.isContiguous)
        assertFalse(negative.allInRange(2))
    }

    @Test
    fun `snapshot keeps max-int boundary indices non-contiguous and out of bound`() {
        val boundary = ComponentIndices.snapshot(listOf(Int.MAX_VALUE))

        assertFalse(boundary.isContiguous)
        assertFalse(boundary.allInRange(Int.MAX_VALUE))
    }

    @Test
    fun `snapshot keeps duplicate indices non-contiguous`() {
        val duplicate = ComponentIndices.snapshot(listOf(0, 0))

        assertFalse(duplicate.isContiguous)
        assertEquals(listOf(0, 0), duplicate)
    }

    @Test
    fun `select returns an empty selection when nothing matches`() {
        val empty = ComponentIndices.select(4) { false }

        assertTrue(empty.isEmpty())
        assertTrue(empty.allInRange(0))
    }

    @Test
    fun `select collapses contiguous matches into a run`() {
        val slice = ComponentIndices.select(6) { it in 2..4 }

        assertTrue(slice.isContiguous)
        assertEquals(listOf(2, 3, 4), slice)
    }

    @Test
    fun `select retains sparse matches in sorted order`() {
        val sparse = ComponentIndices.select(6) { it % 2 == 0 }

        assertFalse(sparse.isContiguous)
        assertEquals(listOf(0, 2, 4), sparse)
    }

    @Test
    fun `select sparse membership matches only selected values`() {
        val sparse = ComponentIndices.select(6) { it % 2 == 0 }

        assertTrue(sparse.containsValue(2))
        assertFalse(sparse.containsValue(3))
    }
}
