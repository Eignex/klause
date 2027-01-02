package com.eignex.klause.solver.witness
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.math.nextUp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialSourceValidationTest {
    @Test
    fun `an LP polynomial should measure relative slack after cancellation`() {
        val tolerance = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(16)))
        val model = Lp.parse(
            """
            Subject To
            Bounds
                x = 1
                y = 10
            General Constraints
                curve: y = POLY ( 16 x ^ 2 - 8 x )
            Generals
                x y
            End
            """.trimIndent(),
            SemanticOverrides(feasibilityTolerance = tolerance),
        )
        val ready = assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
        val source = assertIs<QuadraticSourceProblem>(ready.attachment.originalSource)
        val coordinates = listOf(BigFraction.ONE, BigFraction.ofLong(10L))

        val result = checkLinearSourceWitness(source.linearized, coordinates, ExecutionControl.Never, source)

        assertIs<LinearSourceCheck.Rejected>(result)
    }

    @Test
    fun `an LP polynomial should accept a constant without an input column`() {
        val model = Lp.parse(
            """
            Subject To
            Bounds
                y = 8
            General Constraints
                curve: y = POLY ( 8 )
            Generals
                y
            End
            """.trimIndent(),
        )
        val ready = assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
        val source = assertIs<QuadraticSourceProblem>(ready.attachment.originalSource)

        val result = checkLinearSourceWitness(source.linearized, listOf(BigFraction.ofLong(8L)),
            ExecutionControl.Never, source)

        assertIs<LinearSourceCheck.Accepted>(result)
    }

    @Test
    fun `a high degree near one should have a bounded source value enclosure`() {
        val function = SourcePolynomialFunction(0, 1, 2, mapOf(bigIntOf(1L shl 30) to BigFraction.ONE))
        val argument = requireNotNull(BigFraction.ofDouble(1.0.nextUp()))

        val value = assertNotNull(function.valueBounds(listOf(argument), ExecutionControl.Never))

        assertTrue(value.lower <= requireNotNull(BigFraction.ofDouble(1.0000002384186075)))
        assertTrue(value.upper >= requireNotNull(BigFraction.ofDouble(1.0000002384186075)))
        assertTrue(value.upper < requireNotNull(BigFraction.ofDouble(1.000001)))
    }

    @Test
    fun `an affine function should permit a ray on the relative tolerance boundary`() {
        val function = SourcePolynomialFunction(0, 1, 2, mapOf(BIG_ONE to BigFraction.ofLong(2)))
        val origin = listOf(BigFraction.ZERO, BigFraction.ZERO)
        val direction = listOf(BigFraction.ONE, BigFraction.ofLong(4))
        val tolerance = SourceTolerance(relative = SemanticRational.of(BIG_ONE, bigIntOf(3)))

        assertTrue(function.permitsRecession(origin, direction, tolerance, ExecutionControl.Never))
    }

    @Test
    fun `exact witness power should compute powers wider than 65536 bits under caller control`() {
        val expected = BigFraction.ofInteger(BIG_ONE shl 70_000)

        val computed = exactWitnessPower(BigFraction.ofLong(2L), bigIntOf(70_000L), ExecutionControl.Never)

        assertEquals(expected, computed)

        var spent = 0L
        val bounded = exactWitnessPower(
            BigFraction.ofLong(2L),
            bigIntOf(70_000L),
            ExecutionControl({ spent >= 100L }, WorkMeter { spent += it }),
        )
        assertNull(bounded)
        assertTrue(spent >= 100L)
    }

    @Test
    fun `polynomial recession check should admit exact powers wider than 65536 bits`() {
        val function = SourcePolynomialFunction(0, 1, 2, mapOf(bigIntOf(70_000L) to BigFraction.ONE))
        val expected = BigFraction.ofInteger(BIG_ONE shl 70_000)

        assertTrue(
            function.permitsRecession(
                listOf(BigFraction.ofLong(2L), expected),
                listOf(BigFraction.ZERO, BigFraction.ZERO),
                tolerance = null,
                ExecutionControl.Never,
            ),
        )
    }
}
