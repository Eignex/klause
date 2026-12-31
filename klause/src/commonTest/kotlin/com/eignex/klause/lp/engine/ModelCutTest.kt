package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ModelCutTest {

    @Test
    fun `numerical cut relaxes positive subnormal rhs upward to negligible dual`() {
        val subnormal = 2.0 * Double.MIN_VALUE
        val row = NumericalCutRow(rhs = subnormal, primal = doubleArrayOf(1.0), capacity = 1)
        assertTrue(row.add(0, 1.0))

        val cut = assertNotNull(row.finish(minEfficacy = 1e-4, global = true))

        assertEquals(NEGLIGIBLE_DUAL, cut.rhs, 0.0)
        assertTrue(cut.rhs > subnormal)
        assertTrue(cut.efficacy > 1e-4)
    }

    @Test
    fun `numerical cut relaxes negative subnormal rhs upward to zero`() {
        val subnormal = -2.0 * Double.MIN_VALUE
        val row = NumericalCutRow(rhs = subnormal, primal = doubleArrayOf(1.0), capacity = 1)
        assertTrue(row.add(0, 1.0))

        val cut = assertNotNull(row.finish(minEfficacy = 1e-4, global = true))

        assertEquals(0.0, cut.rhs, 0.0)
        assertTrue(cut.rhs > subnormal)
    }

    @Test
    fun `numerical cut preserves normal nonzero rhs`() {
        val row = NumericalCutRow(rhs = 1e-6, primal = doubleArrayOf(1.0), capacity = 1)
        assertTrue(row.add(0, 1.0))

        val cut = assertNotNull(row.finish(minEfficacy = 1e-4, global = true))

        assertEquals(1e-6, cut.rhs, 0.0)
    }
}
