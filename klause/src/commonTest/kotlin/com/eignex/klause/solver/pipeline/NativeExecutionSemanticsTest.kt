package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.minimize
import com.eignex.klause.solver.plan.FiniteEngine
import kotlin.test.Test
import kotlin.test.assertSame

class NativeExecutionSemanticsTest {
    @Test
    fun `finite polynomial optimization should retain its source policy on objective decline`() {
        val source = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 1))",
        ).realSource()

        val execution = OpenTheoryPipeline.minimize(source.pipelineRequest(),
            LinearObjective(realCoefficients = doubleArrayOf(1.0)), engine = FiniteEngine.BACKTRACK)

        assertSame(source.semantics, execution.result.semantics)
    }
}
