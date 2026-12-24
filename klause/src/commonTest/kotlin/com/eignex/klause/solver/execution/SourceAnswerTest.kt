package com.eignex.klause.solver.execution

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.nlHeaderRows
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.SUMMED_FACTORS
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.executeRoute
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.pipeline.mpsSemantics
import com.eignex.klause.solver.pipeline.oneOver
import com.eignex.klause.solver.pipeline.openIntegerProductRequest
import com.eignex.klause.solver.pipeline.solveFinite
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.asinh
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class SourceAnswerTest : RuntimeInitializedTest() {
    private fun tenths(count: Long): BigFraction = BigFraction.of(bigIntOf(count), bigIntOf(10))

    // Tenths of an integer column plus one tenth, which the working objective holds scaled by ten.
    private fun maximizedTenths(upper: Long?, vararg rows: LinearSourceRow) = LinearSourceProblem(
        listOf(if (upper == null) LinearSourceVariable("n", true) else sourceVariable("n", true, 0L, upper)),
        rows.toList(),
        LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(10))), oneOver(10), ObjectiveSense.MAXIMIZE),
        mpsSemantics(),
    )

    // The answer as its route states it, before a linear source replaces the value by the one it checked.
    private fun PreparedSourceInvocation.executeRoute(): SourceExecutionResult = SourceRouteRun(
        engineRoute, SourceExecutionRequest(this, finiteRequest = { finiteRequest(it) }), SourceExecutionCallbacks(),
        witnesses = null, onScope = null,
    ).executeRoute()

    private fun optimalValue(result: SourceExecutionResult): SourceValue =
        assertIs<SourceAnswer.Optimal>(result.answer).value

    @Test
    fun `an open linear maximum should be answered as the source states it`() {
        val source = maximizedTenths(null, sourceRow(0 to 2L, upper = 7L))
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED, maximize = true)

        val result = assertIs<SourceExecutionResult.Linear>(invocation.executeRoute())

        assertEquals(SourceValue.Rational(tenths(4)), optimalValue(result))
    }

    @Test
    fun `a finite maximum should be answered as the source states it`() {
        val invocation = prepareSource(
            maximizedTenths(2L), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED, maximize = true,
        )

        val result = assertIs<SourceExecutionResult.Finite>(invocation.executeRoute())

        assertEquals(SourceValue.Rational(tenths(3)), optimalValue(result))
    }

    @Test
    fun `an exact open maximum without a linear result should be answered as the source states it`() {
        // Nine selectors in one row keep the source from binding a linear authority.
        val selectors = 1..9
        val limit = SemanticRational.ofLong(9)
        val source = LinearSourceProblem(
            listOf(sourceVariable("n", true, 0L)) + selectors.map { sourceVariable("b$it", true, 0L, 1L) },
            listOf(sourceRow(0 to 2L, upper = 7L), LinearSourceRow(
                selectors.map { LinearSourceTerm(it, SemanticRational.ONE) }, upper = SemanticRational.ofLong(5),
            )) + selectors.map {
                LinearSourceRow(sourceTerms(0 to 1L), upper = limit, indicator = LinearSourceIndicator(it, true))
            },
            LinearSourceObjective(listOf(LinearSourceTerm(0, oneOver(10))), sense = ObjectiveSense.MAXIMIZE),
            mpsSemantics(),
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
            maximize = true, boundCancellation = ExecutionControl { true },
        )

        val result = assertIs<SourceExecutionResult.Linear>(invocation.executeRoute())

        assertNull(assertIs<OpenTheoryExecution.Optimize>(result.result).result.linearResult)
        assertEquals(SourceValue.Rational(tenths(3)), optimalValue(result))
    }

    @Test
    fun `a numerical maximum over open integer factors should be answered as the source states it`() {
        val request = openIntegerProductRequest(
            null, SUMMED_FACTORS, objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L)),
            maximize = true,
        )

        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))

        assertEquals(SourceValue.Rational(BigFraction.ofLong(7)), optimalValue(result))
    }

    @Test
    fun `a nonrational numerical maximum should be answered as an optimum within its gap`() {
        // asinh(x) + x / 2 grows over -2 to 3.
        val source = AmplNl.parse(nlHeaderRows(
            "1 0 1 0 0 0", nonlinear = "0 1", nonlinearVariables = "1 0 0", nonzeros = "0 1",
        ) + """
            O0 1
            o50
            v0
            b
            0 -2 3
            G0 1
            0 0.5
        """.trimIndent())
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
            maximize = true,
        )

        val answer = assertIs<SourceAnswer.Optimal>(invocation.executeRoute().answer)

        val bound = assertIs<SourceValue.Rational>(assertNotNull(answer.gapBound).value)
        assertEquals(asinh(3.0) + 1.5, bound.value.toDouble(), 2e-2)
    }

    @Test
    fun `an algebraic maximum should be answered as the source states it`() {
        val source = SmtLibPolynomial.parse("(declare-const x Real) (assert (and (>= x 1) (<= x 2)))").realSource()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val square = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ONE, x, x)))
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source, ProblemSettings()), FiniteEngine.BACKTRACK, square, ObjectiveSense.MAXIMIZE,
        ))

        val result = assertIs<SourceExecutionResult.Quadratic>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        assertEquals(BigFraction.ofLong(4), assertIs<SourceValue.Algebraic>(optimalValue(result)).value.rational)
    }

    @Test
    fun `a transcendental maximum should be answered as the source states it`() {
        val source = admitSmt("(declare-const x Real) " +
            "(assert (= (exp x) (exp 1))) (maximize (+ (* 2 x) 3)) (check-sat)").source
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, maximize = true)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation))

        assertIs<SourceExecutionResult.TranscendentalOptimization>(result)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(5)), optimalValue(result))
    }

    @Test
    fun `a satisfying portfolio should be answered with the point it streamed`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf(
            Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 3L),
        ))

        val result = prepareSource(SourceAttachment(source)).solveFinite { finiteRequest(it, FiniteEngine.BACKTRACK) }

        assertEquals("3", assertIs<SourceAnswer.Satisfied>(result.answer).point.intValue(0))
    }

    @Test
    fun `an enumeration stopped by its cap should be answered with a point it streamed`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray())

        val result = prepareSource(SourceAttachment(source), ExecutionOperation.ENUMERATE, FiniteEngine.FIXED)
            .solveFinite { finiteRequest(it, solutionCap = 2L) }

        assertIs<SourceAnswer.Satisfied>(result.answer)
    }

    @Test
    fun `a caller score should be answered with its best point and no source value`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray())
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SourceAttachment(source), FiniteEngine.FIXED, Objective { (it.intValue(0) - 2.0) * (it.intValue(0) - 2.0) },
        ))

        val answer = assertIs<SourceAnswer.Scored>(invocation.solveFinite().answer)

        assertEquals("2", answer.point.intValue(0))
        assertEquals(true, answer.optimal)
    }
}
