package com.eignex.klause.solver.source
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.solver.pipeline.mpsSemantics
import com.eignex.klause.solver.pipeline.oneOver
import com.eignex.klause.solver.pipeline.solveUnpresolved
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceAttachment
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class PreparedLinearSourceTest(private val sense: ObjectiveSense) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun directions(): List<ObjectiveSense> = ObjectiveSense.entries
    }

    @Test
    fun `finite backtracking should solve an absolute envelope with a source objective gap`() {
        val source = LinearSourceProblem(
            listOf(
                sourceVariable("x", true, 0L, 1L),
                sourceVariable("r", false, 1L, 2L),
            ),
            emptyList(),
            LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(2)), LinearSourceTerm(1, SemanticRational.ONE)),
                sense = sense),
            mpsSemantics(SourceTolerance(oneOver(8)), OptimalityTolerance(oneOver(16))),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
            ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK,
            maximize = sense == ObjectiveSense.MAXIMIZE, linearToleranceEnvelope = true))

        val result = invocation.solveUnpresolved(ExecutionOptions(ExecutionOption.nodeLimit(128)))

        val expected = if (sense == ObjectiveSense.MINIMIZE) 7L else 21L
        assertEquals(BigFraction.of(bigIntOf(expected), bigIntOf(8)), result.linearSource?.incumbent?.objective)
    }
}
