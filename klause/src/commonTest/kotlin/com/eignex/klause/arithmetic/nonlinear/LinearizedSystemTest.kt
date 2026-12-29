package com.eignex.klause.arithmetic.nonlinear

import kotlin.test.Test
import kotlin.test.assertEquals

class LinearizedSystemTest {
    private fun system() = LinearizedSystem(doubleArrayOf(0.0, 0.0), booleanArrayOf(true, true), initialEntries = 4)

    @Test
    fun `cancelling entries on one column leave the row norm once merged`() {
        val system = system()
        system.entry(0, 3.0)
        system.entry(0, -3.0)
        system.entry(1, 2.0)

        system.mergeRepeatedColumns()

        assertEquals(2.0, system.rowNorm())
    }

    @Test
    fun `a dropped row leaves nothing to the next one`() {
        val system = system()
        system.entry(0, 3.0)
        system.dropRow()

        system.entry(1, 2.0)

        assertEquals(2.0, system.rowNorm())
    }
}
