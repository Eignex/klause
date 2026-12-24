package com.eignex.klause.solver.pipeline

import com.eignex.klause.bnb.linear.integralRay
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals

class NumericalSourceRaysTest {
    @Test
    fun `integralRay should clear ratios that binary64 cannot state`() {
        val ray = doubleArrayOf(0.5, -1.0, -3.0 / 7.0, 1.0 / 3.0).integralRay(1, ExecutionControl.Never)

        assertEquals(listOf(10.5, -21.0, -9.0, 7.0), ray?.map { it.toDouble() })
    }

    @Test
    fun `integralRay should scale a ray whose steps differ by many orders of magnitude`() {
        val ray = doubleArrayOf(1.0, 3e-8).integralRay(0, ExecutionControl.Never)

        assertEquals(listOf(1e8, 3.0), ray?.map { it.toDouble() })
    }
}
