package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.pow
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearSourceExecutionPowerTest {
    @Test
    fun `a fixed zero should not contribute to a numerical nonzero count`() {
        val source = Lp.parse(
            """
            Subject To
            Bounds
                x = 0
                n = 1
            General Constraints
                n = NORM ( 0 ) ( x )
            Generals
                n
            End
            """.trimIndent(),
            relativeSlack(16L),
        )
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()))

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
            nodeBudget = NodeBudget(100)))

        assertEquals(LinearSourceConclusion.UNSATISFIABLE, result.linearSource?.conclusion)
    }

    @Test
    fun `a fractional LP power should accept the relative result limit`() {
        val source = Lp.parse(
            """
            Subject To
            Bounds
                x = 9
                y = 2.75
            General Constraints
                y = POW ( x ^ 0.5 )
            Generals
                x
            End
            """.trimIndent(),
            relativeSlack(23L),
        )
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), engine = FiniteEngine.FIXED)
        val point = Sample(booleanArrayOf(), longArrayOf(9L), doubleArrayOf(2.75))

        assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never),
        )
    }

    @Test
    fun `a numerical MPS power should retain its reciprocal root witness`() {
        val source = Mps.parse(
            """
            NAME FUNCTION
            ROWS
             N OBJ
            COLUMNS
             X OBJ 0
             Y OBJ 0
            BOUNDS
             FX B X 4
             FX B Y 0.5
            GENCONS
             POW RECIPROOT
                X Y
                -0.5
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(4.0, 0.5))

        val checked = assertIs<LinearSourceCheck.Accepted>(
            assertNotNull(invocation.linearSource).check(point, ExecutionControl.Never),
        )
        assertTrue(checked.witness.exact)
    }

    @Test
    fun `a bounded wide dyadic power should return an original source witness`() {
        val slack = BigFraction.ofLong(10_000_000L).reciprocal()
        val two = BigFraction.ofLong(2L)
        for ((writtenExponent, writtenResult) in listOf("0.1" to "1.0717734625", "0.2" to "1.148698354997035")) {
            val nominalResult = assertNotNull(BigFraction.ofDouble(writtenResult.toDouble()))
            for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
                val outcome = boundedPower(format, "2", writtenResult, writtenExponent)

                val context = "${format.name} exponent $writtenExponent"
                val expected = if (format == SourceFormat.LP) LinearSourceConclusion.SATISFIABLE
                else LinearSourceConclusion.OPTIMAL
                assertEquals(expected, outcome.conclusion, context)
                val (base, result) = assertNotNull(outcome.incumbent, context).values
                assertTrue(base >= two - slack && base <= two + slack, context)
                assertTrue(result >= nominalResult - slack && result <= nominalResult + slack, context)
                assertTrue(abs(base.toDouble().pow(writtenExponent.toDouble()) - result.toDouble()) <= 1e-7, context)
            }
        }
    }

    @Test
    fun `a fixed power result should recover a bounded base witness`() {
        val slack = BigFraction.ofLong(10_000_000L).reciprocal()
        val nominalResult = assertNotNull(BigFraction.ofDouble(1.0717734625))
        val lower = BigFraction.ofLong(3L) * BigFraction.ofLong(2L).reciprocal() - slack
        val upper = BigFraction.ofLong(5L) * BigFraction.ofLong(2L).reciprocal() + slack
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "1.5", "1.0717734625", "0.1", upperBase = "2.5")

            val expected = if (format == SourceFormat.LP) LinearSourceConclusion.SATISFIABLE
            else LinearSourceConclusion.OPTIMAL
            assertEquals(expected, outcome.conclusion, format.name)
            val (base, result) = assertNotNull(outcome.incumbent, format.name).values
            assertTrue(base >= lower && base <= upper, format.name)
            assertTrue(result >= nominalResult - slack && result <= nominalResult + slack, format.name)
            assertTrue(abs(base.toDouble().pow(0.1) - result.toDouble()) <= 1e-7, format.name)
        }
    }

    @Test
    fun `a bounded wide dyadic power should admit relative result slack`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "2", "1.073", "0.1", relativeSlack(1000L))

            val (base, result) = assertNotNull(outcome.incumbent, format.name).values
            val power = base.toDouble().pow(0.1)
            val y = result.toDouble()
            val residual = y - power
            assertTrue(residual > 0.0 && residual <= 0.001 * (power + y), format.name)
        }
    }

    @Test
    fun `a bounded wide dyadic power should refute a result beyond its band`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "2", "1.071774", "0.1")

            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion, format.name)
        }
    }

    @Test
    fun `a positive wide dyadic power should include the zero base`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "0", "0", "0.1", nodes = 20)

            assertEquals(listOf(BigFraction.ZERO, BigFraction.ZERO), outcome.incumbent?.values, format.name)
        }
    }

    @Test
    fun `a negative wide dyadic power should exclude the zero base`() {
        for (format in listOf(SourceFormat.LP, SourceFormat.MPS)) {
            val outcome = boundedPower(format, "0", "1", "-0.1", relativeSlack(100_000L))

            assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion, format.name)
        }
    }

    private fun boundedPower(
        format: SourceFormat,
        base: String,
        result: String,
        exponent: String,
        overrides: SemanticOverrides = SemanticOverrides(),
        nodes: Long = 40,
        upperBase: String = base,
    ): LinearSourceOutcome {
        val source: DeferredSource = if (format == SourceFormat.LP) {
            val baseBounds = if (base == upperBase) "x = $base" else "$base <= x <= $upperBase"
            Lp.parse(
                """
                Subject To
                Bounds
                 $baseBounds
                 y = $result
                General Constraints
                 y = POW ( x ^ $exponent )
                End
                """.trimIndent(),
                overrides,
            )
        } else {
            val baseLower = if (base == upperBase) "FX B X $base" else "LO B X $base"
            val baseUpper = if (base == upperBase) "" else "UP B X $upperBase"
            Mps.parse(
                """
                NAME POWER
                ROWS
                 N OBJ
                COLUMNS
                 X OBJ 0
                 Y OBJ 0
                BOUNDS
                 $baseLower
                 $baseUpper
                 FX B Y $result
                GENCONS
                 POW CURVE
                    X Y
                    $exponent
                ENDATA
                """.trimIndent(),
                overrides,
            )
        }
        val operation = if (format == SourceFormat.LP) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), operation, FiniteEngine.FIXED)
        return assertNotNull(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(),
            nodeBudget = NodeBudget(nodes))).linearSource)
    }

    @Test
    fun `a numerical quadratic incumbent should omit zero norm selectors`() {
        val source = Mps.parse(
            """
            NAME COUNTQ
            ROWS
             N OBJ
            COLUMNS
             MARK0 'MARKER' 'INTORG'
             X OBJ 1
             MARK1 'MARKER' 'INTEND'
             N OBJ 1
            BOUNDS
             FX BND X 1
             FX BND N 1
            GENCONS
             NORM 0 count
              N
              X
            QUADOBJ
             X X 2
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val publications = ArrayList<SourceIncumbentPublication>()

        SourceSetup.execute(
            SourceExecutionRequest(invocation, polynomial = PolynomialTheoryParams(maximumWork = 100_000)),
            SourceExecutionCallbacks(onLinearIncumbent = publications::add),
        )

        val sample = publications.last().sample
        assertEquals(0, sample.numBoolVars)
        assertEquals(1, sample.numIntVars)
        assertEquals(1, sample.numRealVars)
    }
}
