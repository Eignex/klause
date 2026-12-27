package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.realProblem
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class IndependentSourceWitnessTest {
    @Test
    fun `unused real declarations without a finite value should withhold witness composition`() {
        for ((lower, upper) in listOf(
            Double.NaN to 1.0,
            0.0 to Double.NaN,
            Double.POSITIVE_INFINITY to Double.POSITIVE_INFINITY,
            Double.NEGATIVE_INFINITY to Double.NEGATIVE_INFINITY,
            2.0 to 1.0,
        )) {
            val source = realProblem(realLower = doubleArrayOf(lower), realUpper = doubleArrayOf(upper))

            val point = joinIndependentWitnesses(source, emptyList(), ExecutionControl.Never)

            assertNull(point)
        }
    }

    @Test
    fun `unused real coordinates should receive a value inside their declared bounds`() {
        for ((lower, upper, expected) in listOf(
            Triple(2.0, 3.0, "2"),
            Triple(Double.NEGATIVE_INFINITY, -2.0, "-2"),
            Triple(Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, "0"),
        )) {
            val source = realProblem(realLower = doubleArrayOf(lower), realUpper = doubleArrayOf(upper))

            val point = joinIndependentWitnesses(source, emptyList(), ExecutionControl.Never)

            assertEquals(expected, assertNotNull(point).realValue(0))
        }
    }

    @Test
    fun `unused integer declarations should intersect declared values with model bounds`() {
        val declared = IntDomain(0, 4).excludeValue(1).excludeValue(3)
        val modelBounds = IntBounds.fromModelBounds(longArrayOf(1L), longArrayOf(4L), null, null)
        val source = Problem.of(
            0,
            1,
            SourceIntDomains.ofDomains(arrayOf(declared), modelBounds = modelBounds),
            emptyArray(),
        )

        val point = joinIndependentWitnesses(source, emptyList(), ExecutionControl.Never)

        assertEquals("2", assertNotNull(point).intValue(0))
    }

    @Test
    fun `unused integer declarations with disjoint values and model bounds should withhold witness composition`() {
        val declared = assertNotNull(IntDomain(0, 4).excludeValues(longArrayOf(1L, 2L, 3L)))
        val modelBounds = IntBounds.fromModelBounds(longArrayOf(1L), longArrayOf(3L), null, null)
        val source = Problem.of(
            0,
            1,
            SourceIntDomains.ofDomains(arrayOf(declared), modelBounds = modelBounds),
            emptyArray(),
        )

        val point = joinIndependentWitnesses(source, emptyList(), ExecutionControl.Never)

        assertNull(point)
    }
}
