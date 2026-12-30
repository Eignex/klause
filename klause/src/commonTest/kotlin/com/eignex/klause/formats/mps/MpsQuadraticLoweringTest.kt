package com.eignex.klause.formats.mps

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.MipPreparedMetadata
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.executeLinearSource
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class MpsQuadraticLoweringTest {
    @Test
    fun `interrupted exact quadratic preparation should leave the source reusable`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val model = Mps.parse(
            """
                ROWS
                 N OBJ
                COLUMNS
                 X OBJ 1
                QUADOBJ
                 X X 2
                ENDATA
            """.trimIndent(),
            exact,
        )
        var polls = 0

        val interrupted = model.toProblem(ProblemSettings(), exact, ExecutionControl { ++polls >= 5 })

        assertNull(interrupted)
        assertEquals(listOf("X"), model.toProblem().columns.map { it.name })
    }

    @Test
    fun `interrupted exact function preparation should leave the source reusable`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())
        val model = Mps.parse(
            """
                ROWS
                 N OBJ
                COLUMNS
                 X OBJ 1
                 Y OBJ 1
                GENCONS
                 SIN f
                  X Y
                ENDATA
            """.trimIndent(),
            exact,
        )
        var polls = 0

        val interrupted = assertIs<DeferredSourceOutcome.Declined>(
            model.prepare(ProblemSettings(), ExecutionControl { ++polls >= 5 }),
        )

        assertEquals(TerminationReason.Cancelled, interrupted.reason)
        val ready = assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
        val metadata = assertIs<MipPreparedMetadata>(ready.metadata)
        assertEquals(listOf("X", "Y"), metadata.functionColumnNames)
    }

    @Test
    fun `objective cancellation should expose a nonsymmetric matrix during preparation`() {
        val source = """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
                X OBJ 0
                Y OBJ 0
            QUADOBJ
                X Y -10000000000000000
            QMATRIX
                X Y 10000000000000000
                X Y 1
                Y X 10000000000000000
            ENDATA
        """.trimIndent()

        val parsed = Mps.parse(source)

        assertFailsWith<MpsFormatException> { parsed.prepare(ProblemSettings()) }
        assertIs<DeferredSourceOutcome.Ready>(
            Mps.parse(source.replace("X Y 1\n", "")).prepare(ProblemSettings()),
        )
    }

    @Test
    fun `cancelling MPS piecewise ordered set and quadratic preparation should leave the model reusable`() {
        val text = buildString {
            appendLine("NAME DEFERRED")
            appendLine("ROWS")
            appendLine(" N OBJ")
            appendLine("COLUMNS")
            appendLine(" X OBJ 0")
            appendLine(" Y OBJ 1")
            for (i in 1..64) appendLine(" V$i OBJ 1")
            appendLine("SOS")
            appendLine(" S1 ORDER")
            for (i in 64 downTo 1) appendLine("    V$i $i")
            appendLine("GENCONS")
            appendLine(" PWL CURVE")
            appendLine(" X Y")
            for (i in 0..64) appendLine("  $i ${i * 2}")
            appendLine("QUADOBJ")
            for (i in 1..32) appendLine(" V$i V$i 2")
            appendLine("ENDATA")
        }
        val model = Mps.parse(text)
        var polls = 0
        val cancelled = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
            cancellation = ExecutionControl { ++polls >= 20 },
        )
        val declined = assertDeclined(SourceSetup.execute(SourceExecutionRequest(cancelled)))
        assertEquals(TerminationReason.Cancelled, declined)

        val ready = assertIs<DeferredSourceOutcome.Ready>(model.prepare(ProblemSettings()))
        val quadratic = assertIs<QuadraticSourceProblem>(ready.attachment.originalSource)
        assertEquals(2, quadratic.affine.extensions.size)
    }

    @Test
    fun `a numerical quadratic result should retain its source identity and original column`() {
        val model = Mps.parse(
            """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
                X OBJ -4
            BOUNDS
             FX B X 2
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val source = assertIs<QuadraticSourceProblem>(invocation.source.originalSource)

        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(2.0))
        val publication = SourceIncumbentPublication(1L, sample, SourceValue.Rational(BigFraction.ZERO))
        val request = SourceExecutionRequest(invocation)

        val result = executeLinearSource(request, SourceExecutionCallbacks()) { _, callbacks, _ ->
            callbacks.onLinearIncumbent?.invoke(publication)
            invocation.declined(TerminationReason.Unsupported)
        }
        val outcome = assertNotNull(result.linearSource)
        val point = assertNotNull(outcome.incumbent)

        assertSame(source, invocation.source.originalSource)
        val plan = assertNotNull(invocation.preparedPlan)
        assertSame(source, plan.originalSource)
        assertEquals(0, plan.realCoordinate(0))
        val coordinate = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        assertEquals(coordinate, plan.workingCoordinate(coordinate))
        assertSame(source, outcome.quadraticSource)
        assertSame(source, point.quadraticSource)
        assertEquals(listOf("X"), point.source.variables.map { it.name })
        val x = point.values.single()
        assertEquals(x * x - BigFraction.ofLong(4) * x, point.objective)
    }

    @Test
    fun `numerical MPS quadratic objective with an unbounded integer should find its optimum`() {
        val model = Mps.parse(
            """
            NAME QPINT
            ROWS
             N OBJ
             L C1
            COLUMNS
                M0 'MARKER' 'INTORG'
                X OBJ -6 C1 1
                M1 'MARKER' 'INTEND'
                Y C1 1
            RHS
                R C1 7
            BOUNDS
             PL B X
            QUADOBJ
                X X 2
            ENDATA
            """.trimIndent(),
        )
        val invocation = prepareSource(
            SourceAttachment(model, ProblemSettings()),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        assertEquals(SourceArithmetic.NUMERICAL, invocation.arithmetic)

        val outcome = assertNotNull(
            SourceSetup.execute(SourceExecutionRequest(invocation)).linearSource,
        )

        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertEquals(BigFraction.ofLong(3), incumbent.values[0])
        assertEquals(BigFraction.ofLong(-9), incumbent.objective)
    }
}
