package com.eignex.klause.solver.pipeline

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class NumericalSourceRaysTest {
    @Test
    fun `integralRay should clear ratios that binary64 cannot state`() {
        val ray = doubleArrayOf(0.5, -1.0, -3.0 / 7.0, 1.0 / 3.0).integralRay(1, ExecutionControl.Never)

        assertEquals(listOf(10.5, -21.0, -9.0, 7.0).map { BigFraction.ofDouble(it) }, ray)
    }

    @Test
    fun `integralRay should decline a step that needs a huge multiple`() {
        assertNull(doubleArrayOf(1.0, 3e-8).integralRay(0, ExecutionControl.Never))
    }
}
