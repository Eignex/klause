package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertSame

class NativeExecutionSemanticsTest {
    @Test
    fun `polynomial execution should retain effective real defaults after cancellation`() {
        val source = SmtLib.parse(
            "(declare-const x Real) (assert (= (* x x) 1))",
            semanticOverrides = SemanticOverrides(undeclaredReals = BoundsOverride(
                upper = BoundOverride.Value(SemanticRational.ONE),
            )),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source.source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))

        val completed = SourceSetup.execute(SourceExecutionRequest(invocation,
            polynomial = PolynomialTheoryParams(cancellation = ExecutionControl { true })))
        val result = assertIs<SourceExecutionResult.Polynomial>(completed).result.result

        assertIs<OpenTheoryResult.Unknown>(result)
        assertSame(source.semantics, result.semantics)
    }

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
