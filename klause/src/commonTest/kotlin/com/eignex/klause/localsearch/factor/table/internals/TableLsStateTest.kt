package com.eignex.klause.localsearch.factor.table.internals

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals

class TableLsStateTest {
    @Test
    fun `edits after a full rescan should preserve the closest rows`() {
        val state = TableLsState(intArrayOf(0, 0, 0, 0, 0), 3)
        val distances = intArrayOf(1, 2, 1, 3, 1)
        state.rescan(commit = true) { distances[it] }

        state.setDistance(2, 2)
        state.setDistance(4, 3)
        state.setDistance(0, 3)

        assertContentEquals(intArrayOf(1, 2), state.closestRows())
        assertEquals(2, state.minDist)
    }

    @Test
    fun `distance buckets should preserve minimum and row order through edits and reversals`() {
        val distances = intArrayOf(3, 1, 2, 1, 0, 3, 2)
        val state = TableLsState(distances.copyOf(), 3)
        val edits = listOf(
            4 to 2, // min increase (0 -> 1) with tie-break shift to [1, 3]
            1 to 3, // runner-up tie-break shift to [3, 2]
            6 to 0, // min decrease (1 -> 0) to [6, 3]
            2 to 0, // min tie-break shift to [2, 6]
        )
        for ((row, after) in edits) {
            val before = distances[row]
            for (distance in listOf(after, before, after)) {
                state.setDistance(row, distance)
                distances[row] = distance
                val expected = distances.indices.sortedWith(compareBy({ distances[it] }, { it })).take(2).toIntArray()
                assertContentEquals(expected, state.closestRows())
                assertEquals(distances.min(), state.minDist)
            }
        }
    }
}
