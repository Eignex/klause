package com.eignex.klause.theory

import com.eignex.klause.factor.arithmetic.RealAbs
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.validation.RealOptimizationResult
import com.eignex.klause.solver.validation.RealOptimizationStep
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class RealLeafOptimizationWorkTest {
    @Test
    fun `independent real choices should reach the optimum within the leaf work allowance`() {
        val source = Problem(
            0, 0, emptyArray(), Array(3) { RealAbs(it, it + 3) },
            numRealVars = 6, realLower = doubleArrayOf(-2.0, -2.0, -2.0, 1.0, 1.0, 1.0),
            realUpper = DoubleArray(6) { 2.0 },
        )
        val leaf = Sample(BooleanArray(0), LongArray(0))
        val costs = listOf(1L, 1L, 1L, 0L, 0L, 0L).map(BigFraction::ofLong)
        val optimization = AbsRealCompletion(source).optimize(leaf, costs)
        var charged = 0L
        // The total includes work from the JVM numerical path.
        val allowance = object : ExecutionControl(accounting = WorkMeter { charged += it }) {
            override fun isCancelled(): Boolean = charged >= 217_500L
        }

        val step = optimization.use { it.advance(allowance) }

        val optimum = assertIs<RealOptimizationResult.Optimum>(
            assertIs<RealOptimizationStep.Completed>(step).result, "charged work $charged",
        )
        assertEquals(BigFraction.ofLong(-6), optimum.value)
        assertEquals(listOf(-2L, -2L, -2L, 2L, 2L, 2L).map(BigFraction::ofLong), optimum.reals)
    }
}
