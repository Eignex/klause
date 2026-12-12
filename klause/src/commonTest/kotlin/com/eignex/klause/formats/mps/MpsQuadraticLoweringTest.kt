package com.eignex.klause.formats.mps

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class MpsQuadraticLoweringTest {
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

        val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(200)))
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
