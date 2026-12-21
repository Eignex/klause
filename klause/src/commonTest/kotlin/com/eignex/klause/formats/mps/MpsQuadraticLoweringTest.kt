package com.eignex.klause.formats.mps

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceIncumbentPublication
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.executeLinearSource
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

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

        val interrupted = model.functionSource(ProblemSettings(), exact, ExecutionControl { ++polls >= 5 })

        assertNull(interrupted)
        assertEquals(listOf("X", "Y"), assertNotNull(model.functionSource()).columnNames)
    }

    @Test
    fun `objective cancellation should expose a nonsymmetric matrix`() {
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

        val error = assertFailsWith<MpsFormatException> { Mps.parse(source) }

        assertTrue(error.message.orEmpty().contains("not symmetric"))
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
        val source = assertNotNull(model.toQuadraticSourceProblem())
        val attachment = SourceAttachment(source, ProblemSettings())
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(attachment, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED),
        )

        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(2.0))
        val publication = SourceIncumbentPublication(1L, sample, SourceValue.Rational(BigFraction.ZERO))
        val request = SourceExecutionRequest(invocation)

        val result = executeLinearSource(request, SourceExecutionCallbacks()) { _, callbacks, _ ->
            callbacks.onLinearIncumbent?.invoke(publication)
            SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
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
}
