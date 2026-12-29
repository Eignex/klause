package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearSourceExecutionAbsoluteSumTest {
    @Test
    fun `a rounded fixed sign maximum should remain inside the source result band`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 1, 3), sourceVariable("y", false, -3, -1),
                sourceVariable("w", false, 0, 20)),
            emptyList(), LinearSourceObjective(sourceTerms(2 to -1L)),
            mpsSemantics(SourceTolerance(absolute = oneOver(10_000_000))), emptySet(),
            listOf(LinearSourceExtension.AbsoluteSum(2, listOf(0, 1))),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED)

        val outcome = assertNotNull(invocation.solveFinite().linearSource)

        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val point = assertNotNull(outcome.incumbent).values
        val w = point[2].toDouble()
        assertTrue(w - (point[0].toDouble() - point[1].toDouble()) <= 1e-7)
        assertEquals(6.0000001, w, 1e-12)
    }
}
