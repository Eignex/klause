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

        positions[63, 0, 260] = 259
        positions[65, 1, 260] = 258

        assertEquals(listOf(259, 1, 0, 258), listOf(
            positions[63, 0, 260], positions[63, 1, 260],
            positions[65, 0, 260], positions[65, 1, 260],
        ))
    }
}
