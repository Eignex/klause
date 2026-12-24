package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.polynomial.sourceAnswer
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SourceExecutionQualificationTest {
    // A point of the source below, beside the private column of its cost.
    private fun point(x: Long, y: Long): Sample {
        val values = listOf(x, y, x + y)
        return Sample(
            booleanArrayOf(), longArrayOf(), DoubleArray(3) { values[it].toDouble() },
            exactReals = values.map { BigFraction.ofLong(it) },
        )
    }

    // x + y minimized over two real columns from 0 to 1.
    private fun minimizedSum(): PreparedSourceInvocation = prepareSource(
        LinearSourceProblem(
            listOf("x", "y").map { sourceVariable(it, false, 0L, 1L) }, emptyList(),
            LinearSourceObjective(sourceTerms(0 to 1L, 1 to 1L)), mpsSemantics(),
        ),
        ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
    )

    // The answer for the minimized sum after a route that ended with `native`.
    private fun answerTo(native: OpenTheoryExecution, published: Sample? = null): SourceAnswer =
        minimizedSum().conclude(native, published).answer

    @Test
    fun `an optimum whose bound leaves a gap should be answered as an incumbent`() {
        val native = OpenTheoryExecution.Optimize(OpenTheoryOptimum.Optimal(
            OpenTheoryAssignment.Sampled(point(1, 0)), BigFraction.ONE, SolveStats.EMPTY, gapBound = BigFraction.ZERO,
        ))

        assertIs<SourceAnswer.Incumbent>(answerTo(native))
    }

    @Test
    fun `an optimum its own point contradicts should be answered with the checked value`() {
        val answer = assertIs<SourceAnswer.Incumbent>(answerTo(nativeOptimum(point(1, 0), BigFraction.ZERO)))

        assertEquals(SourceValue.Rational(BigFraction.ONE), answer.value)
    }

    @Test
    fun `a linear proof of another value should leave its point an incumbent`() {
        val scope = SourceScope(SourceRevision("working", "exact"),
            objective = SourceObjective("cost", ObjectiveSense.MINIMIZE))
        val proof = SourceEvidence(scope, SourceClaim.Optimal(point(0, 0), SourceValue.Rational(BigFraction.ZERO)),
            SourceDerivation.SourceWitness)
        val linear = LinearOptimizationResult(scope, proof, null, point(1, 0), BigFraction.ONE,
            TerminationReason.SearchExhausted, SolveStats.EMPTY)
        val native = OpenTheoryExecution.Optimize(OpenTheoryOptimum.Optimal(
            OpenTheoryAssignment.Sampled(point(1, 0)), BigFraction.ONE, SolveStats.EMPTY, linear,
        ))

        assertIs<SourceAnswer.Incumbent>(answerTo(native))
    }

    @Test
    fun `a quadratic bound its point misses should leave the point an incumbent`() {
        val invocation = minimizedSum()
        val arithmetic = AlgebraicArithmetic()
        val certificate = QuadraticCertificate.attested(
            ModelIdentity.of(Problem(0, 0, emptyArray(), emptyArray()), LinearObjective()), null, QuadraticClaim.Bound,
        )
        val optimum = QuadraticOptimizationResult.Optimal(
            QuadraticIncumbent(point(1, 0), arithmetic.rational(BigFraction.ONE)),
            QuadraticObjectiveBound(arithmetic.rational(BigFraction.ZERO), false, certificate), certificate,
            ObjectiveSense.MINIMIZE, SolveStats.EMPTY,
        )

        val result = executeLinearSource(SourceExecutionRequest(invocation), SourceExecutionCallbacks()) { _, _, _ ->
            SourceExecutionResult(
                invocation, optimum.sourceAnswer(invocation),
                NativeEvidence.Quadratic(QuadraticOptimizationExecution(optimum, PolynomialTheoryStats(), 0L, 0L)),
            )
        }

        assertIs<SourceAnswer.Incumbent>(result.answer)
    }

    @Test
    fun `an optimum should carry over to an accepted point of equal value`() {
        val answer = answerTo(nativeOptimum(point(0, 1), BigFraction.ONE), published = point(1, 0))

        assertEquals("1", assertIs<SourceAnswer.Optimal>(answer).point.realValue(0))
    }

    @Test
    fun `a rejected optimum should be answered with the point accepted before it`() {
        val answer = answerTo(nativeOptimum(point(-1, 0), BigFraction.MINUS_ONE), published = point(1, 0))

        assertEquals("1", assertIs<SourceAnswer.Incumbent>(answer).point.realValue(0))
    }

    @Test
    fun `a withheld source witness should leave the answer undecided`() {
        for (text in listOf("(declare-const b Bool) (assert b)", "(declare-const x Real) (assert (= x 1.0))")) {
            val source = admitSmt(text).source
                .withWitnessValidator { _, _ -> SourceEvidenceCheck.Rejected("invalid source") }

            val result = prepareSource(source).solveFinite { finiteRequest(it, FiniteEngine.BACKTRACK) }

            assertIs<SourceAnswer.Undecided>(result.answer, text)
        }
    }

    @Test
    fun `a scored optimum the conclusion does not confirm should keep its point`() {
        val scored = SourceAnswer.Scored(OpenTheoryAssignment.Sampled(point(1, 0)), optimal = true)

        val answer = scored.weakenedTo(LinearSourceConclusion.SATISFIABLE, SourceAnswer.Satisfied(scored.point))

        assertEquals(scored.copy(optimal = false), answer)
    }

    // A function minimum over one real, whose witnesses are checked by `check`.
    private fun functionMinimum(check: () -> SourceEvidenceCheck): SourceAttachment =
        admitSmt("(declare-const x Real) (assert (= (exp x) (exp 1))) (minimize x)").source
            .withWitnessValidator { _, _ -> check() }

    // The function minimum stopped after it published a point, as `answer` states it.
    private fun stoppedFunctionRun(source: SourceAttachment, answer: SourceAnswer): SourceExecutionResult {
        val stopped = OpenTheoryOptimum.Bounded(null, null, TerminationReason.BudgetExhausted, SolveStats.EMPTY)
        val published = SourceIncumbentPublication(1L, point(1, 0), SourceValue.Rational(BigFraction.ONE))
        val native = OpenTheoryExecution.Optimize(stopped, OpenEvidence(publication = published))
        return SourceExecutionResult(
            prepareSource(source, ExecutionOperation.OPTIMIZE), answer, NativeEvidence.Open(native),
            RouteWork.Transcendental(1L, representationDeclined = false),
        )
    }

    @Test
    fun `a point that only a function optimization published should not be checked again`() {
        var checks = 0
        val source = functionMinimum {
            checks++
            SourceEvidenceCheck.Checked
        }

        SourceWitnessPublication(source, ExecutionControl.Never)
            .qualify(stoppedFunctionRun(source, SourceAnswer.Undecided()))

        assertEquals(0, checks)
    }

    @Test
    fun `a function optimization whose answered point is rejected should be declined`() {
        val source = functionMinimum { SourceEvidenceCheck.Rejected("invalid source") }
        val answer = SourceAnswer.Incumbent(
            OpenTheoryAssignment.Sampled(point(1, 0)), SourceValue.Rational(BigFraction.ONE),
        )

        val result = SourceWitnessPublication(source, ExecutionControl.Never)
            .qualify(stoppedFunctionRun(source, answer))

        assertEquals(TerminationReason.RepresentationDeclined, assertDeclined(result))
    }
}
