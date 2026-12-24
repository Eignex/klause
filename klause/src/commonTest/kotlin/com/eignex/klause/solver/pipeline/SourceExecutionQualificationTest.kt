package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.stats.SolveStats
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

    // The answer for x + y minimized over two real columns from 0 to 1, after a route that ended with `native`.
    private fun answerTo(native: OpenTheoryExecution, published: Sample? = null): SourceAnswer = prepareSource(
        LinearSourceProblem(
            listOf("x", "y").map { sourceVariable(it, false, 0L, 1L) }, emptyList(),
            LinearSourceObjective(sourceTerms(0 to 1L, 1 to 1L)), mpsSemantics(),
        ),
        ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
    ).conclude(native, published).answer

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
}
