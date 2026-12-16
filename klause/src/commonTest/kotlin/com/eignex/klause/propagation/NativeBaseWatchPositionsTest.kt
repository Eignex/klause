package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class NativeBaseWatchPositionsTest {
    @Test
    fun `positions should reserve less than two integers per binary clause`() {
        val row = Clause(intArrayOf(0, 2))
        val positions = NativeBaseWatchPositions(Array(100) { row })

        assertTrue(positions.primitiveBytes < 100L * 2L * Int.SIZE_BYTES)
    }

    @Test
    fun `positions should preserve wide indices across mask words`() {
        val short = Clause(intArrayOf(0, 2))
        val long = Clause(IntArray(260) { 2 * it })
        val rows = Array(66) { if (it == 63 || it == 65) long else short }
        val positions = NativeBaseWatchPositions(rows)

        positions.move(63, 0, 260, 259)
        positions.move(65, 1, 260, 258)

        assertEquals(listOf(259, 1, 0, 258), listOf(
            positions[63, 0, 260], positions[63, 1, 260],
            positions[65, 0, 260], positions[65, 1, 260],
        ))
    }

    @Test
    fun `positions should preserve both watches when allocated pages become contiguous`() {
        val row = Clause(IntArray(8) { 2 * it })
        val positions = NativeBaseWatchPositions(Array(257) { row })

        positions.move(0, 1, 8, 5)
        val copyWork = positions.move(256, 0, 8, 6)
        positions.move(0, 0, 8, 7)

        assertTrue(copyWork > 0L)
        assertEquals(listOf(7, 5, 0, 1, 6, 1), listOf(
            positions[0, 0, 8], positions[0, 1, 8],
            positions[255, 0, 8], positions[255, 1, 8],
            positions[256, 0, 8], positions[256, 1, 8],
        ))
    }
}
