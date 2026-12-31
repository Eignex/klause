package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.optimize
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertSame

class OpenTheoryPipelineTest {
    @Test
    fun `incomplete polynomial optimization should retain its source policy`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 1))",
        ).realSource()

        val execution = OpenTheoryPipeline.optimize(source.pipelineRequest(),
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
            PolynomialTheoryParams(maximumWork = 0), FiniteEngine.BACKTRACK)

        assertIs<QuadraticOptimizationResult.Unknown>(execution.result)
        assertSame(source.semantics, execution.semantics)
    }
}
