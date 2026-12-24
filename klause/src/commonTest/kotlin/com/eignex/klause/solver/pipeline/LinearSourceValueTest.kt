package com.eignex.klause.solver.pipeline

import com.eignex.klause.bnb.linear.linearValue
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals

class LinearSourceValueTest {
    private val scope = SourceScope(
        SourceRevision("value", "exact-affine"),
        objective = SourceObjective("cost", ObjectiveSense.MINIMIZE),
    )

    @Test
    fun `source values should keep non dyadic coefficients and coordinate authority`() {
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val third = BigFraction.ofLong(3).reciprocal()
        val source = SourceProofContext(scope, setOf(real), emptyMap(), mapOf(real to third))
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0 / 3.0), exactReals = listOf(third))

        val value = source.linearValue(sample, ExecutionControl.Never)

        assertEquals(BigFraction.ofLong(9).reciprocal(), value)
    }

    @Test
    fun `wide integer source values should not project through long or double`() {
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val source = SourceProofContext(
            scope,
            setOf(integer),
            emptyMap(),
            mapOf(integer to BigFraction.ofLong(7)),
            BigFraction.MINUS_ONE,
        )
        val sample = Sample(booleanArrayOf(), longArrayOf(), exactInts = listOf(parseBigInt("18446744073709551616")))

        val value = source.linearValue(sample, ExecutionControl.Never)

        assertEquals(BigFraction.of(parseBigInt("129127208515966861311"), BIG_ONE), value)
    }
}
