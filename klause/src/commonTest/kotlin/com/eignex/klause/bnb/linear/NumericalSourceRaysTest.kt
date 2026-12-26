package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NumericalSourceRaysTest {
    @Test
    fun `integralRay should clear ratios that binary64 cannot state`() {
        val ray = doubleArrayOf(0.5, -1.0, -3.0 / 7.0, 1.0 / 3.0).integralRay(1, ExecutionControl.Never)

        assertEquals(listOf(10.5, -21.0, -9.0, 7.0), ray?.toDoubleList())
    }

    @Test
    fun `integralRay should scale a ray whose steps differ by many orders of magnitude`() {
        val ray = doubleArrayOf(1.0, 3e-8).integralRay(0, ExecutionControl.Never)

        assertEquals(listOf(1e8, 3.0), ray?.toDoubleList())
    }

    @Test
    fun `integralRay should decline when denominator scaling overflows 64-bit integers`() {
        val primes = longArrayOf(1_000_003L, 1_000_033L, 1_000_037L, 1_000_039L)
        val direction = DoubleArray(primes.size + 1) { if (it == 0) 1.0 else 1.0 / primes[it - 1].toDouble() }

        assertNull(direction.integralRay(0, ExecutionControl.Never))
    }

    @Test
    fun `numerical source rays should confirm a descending ray along a held product in binary64`() {
        val tolerance = SourceTolerance(SemanticRational.of(bigIntOf(1L), bigIntOf(1_000_000L)))
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 0) },
            factors = arrayOf(Product(0, 1, 2)),
            openIntLo = booleanArrayOf(false, true, true),
            openIntHi = booleanArrayOf(true, true, true),
            semantics = SourceSemantics(
                SourceFormat.IR,
                floats = FloatSemantics.Continuous,
                feasibilityTolerance = tolerance,
            ).resolve(),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L))
        val rays = NumericalSourceRays(problem, objective, tolerance) { false }
        val anchor = Sample(BooleanArray(0), longArrayOf(1L, 0L, 0L), DoubleArray(0))

        assertTrue(rays.mayDescend)
        assertTrue(rays.descendFrom(anchor, ExecutionControl.Never))
        assertFalse(rays.admits(anchor))
    }
}
