package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class NativeBaseWatchPositionsTest {
    @Test
    fun `positions should preserve wide indices across mask words`() {
        val short = Clause(intArrayOf(0, 2))
        val long = Clause(IntArray(260) { 2 * it })
        val rows = Array(66) { if (it == 63 || it == 65) long else short }
        val positions = NativeBaseWatchPositions(rows)

        positions.move(63, 0, 260, 259)
        positions.move(65, 1, 260, 258)

        assertEquals(259 to 1, positions.read(63, 260) { a, b -> a to b })
        assertEquals(0 to 258, positions.read(65, 260) { a, b -> a to b })
    }

    @Test
    fun `positions should preserve both watches when allocated pages become contiguous`() {
        val row = Clause(IntArray(8) { 2 * it })
        val positions = NativeBaseWatchPositions(Array(257) { row })

        positions.move(0, 1, 8, 5)
        val copyWork = positions.move(256, 0, 8, 6)
        positions.move(0, 0, 8, 7)

        assertTrue(copyWork > 0L)
        assertEquals(7 to 5, positions.read(0, 8) { a, b -> a to b })
        assertEquals(0 to 1, positions.read(255, 8) { a, b -> a to b })
        assertEquals(6 to 1, positions.read(256, 8) { a, b -> a to b })
    }
}
