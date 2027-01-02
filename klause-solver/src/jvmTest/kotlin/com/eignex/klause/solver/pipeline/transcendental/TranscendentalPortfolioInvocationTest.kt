package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.theory.PolynomialStrategyParams
import com.eignex.klause.solver.theory.TranscendentalTheoryParams
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class TranscendentalPortfolioInvocationTest(private val engine: FiniteEngine) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<Array<FiniteEngine>> = FiniteEngine.entries.map { arrayOf(it) }
    }

    @Test
    fun `parallel invocation should keep common pins without mutating the source`() {
        val source = assertIs<TranscendentalProblem>((
            admitSmt(
                """
            (declare-const b Bool)
            (declare-const x Real)
            (assert b)
            (assert (= (exp x) 1))
            (check-sat)
                """.trimIndent(),
            )).source.originalSource)
        val params = TranscendentalTheoryParams(
            maximumWork = 100000,
            maximumDepth = 0,
            strategy = PolynomialStrategyParams(
                assumptions = Assumptions.None.withBool(0, false),
                localSearch = LocalSearchParams(randomSeed = 0L, maxFlips = 16),
                alnsIterations = 16,
            ),
        )

        val conditioned = OpenTheoryPipeline.execute(source.pipelineRequest(), params, engine, 4)
        val unrestricted = OpenTheoryPipeline.execute(
            source.pipelineRequest(),
            params.copy(
                strategy = params.strategy.copy(assumptions = Assumptions.None),
            ),
            engine,
            4,
        )

        assertTrue(conditioned.result !is OpenTheoryResult.Sat)
        assertIs<OpenTheoryResult.Sat>(unrestricted.result)
    }
}
