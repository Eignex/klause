package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.realProblem
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.sourceProofContext
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryMinimizer
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.optimizeLinear
import com.eignex.klause.solver.pipeline.polynomial.minimize
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame

class ExecutionSemanticsTest {
    @Test
    fun `interrupted open entry points should retain the original source interpretation`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val request = OpenTheoryRequest(source, objective)
        val params = TheoryParams(cancellation = ExecutionControl { true })

        val results = listOf(
            OpenTheoryPipeline.execute(request, params),
            OpenTheoryPipeline.execute(request, params, FiniteEngine.BACKTRACK),
            OpenTheoryPipeline.executePortfolio(request, params),
            OpenTheoryPipeline.searchWithoutTheory(source, params, objective),
            OpenTheoryPipeline.searchWithoutTheory(source, params, objective, FiniteEngine.LOCAL_SEARCH),
            OpenTheoryPipeline.searchWithoutTheory(request.preparedPlan, params, objective, FiniteEngine.LOCAL_SEARCH),
        )

        for (result in results) assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `qualified open optimization should preserve its accepted publication and native verdict`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val request = OpenTheoryRequest(source, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val observed = mutableListOf<SourceIncumbentPublication>()

        val execution = assertIs<OpenTheoryExecution.Optimize>(OpenTheoryPipeline.execute(
            request, TheoryParams(openWorkLimit = 1000), FiniteEngine.BACKTRACK, 1, observed::add,
        ))
        val qualified = assertIs<OpenTheoryExecution.Optimize>(execution.withSourceSemantics(source.semantics))

        assertSame(source.semantics, execution.semantics)
        assertSame(observed.last(), assertNotNull(execution.acceptedIncumbent))
        assertSame(execution.result, qualified.result)
        assertSame(execution.acceptedIncumbent, qualified.acceptedIncumbent)
    }

    @Test
    fun `qualified quadratic optimization should preserve its accepted publication and exact verdict`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ONE, x, x)))
        val observed = mutableListOf<QuadraticIncumbentPublication>()

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), objective, PolynomialTheoryParams(maximumWork = 10000),
            FiniteEngine.BACKTRACK, ObjectiveSense.MINIMIZE, 1, observed::add,
        )
        val qualified = execution.withSourceSemantics(source.semantics)

        assertSame(source.semantics, execution.semantics)
        assertSame(observed.last(), assertNotNull(execution.acceptedIncumbent))
        assertSame(execution.result, qualified.result)
        assertSame(execution.acceptedIncumbent, qualified.acceptedIncumbent)
    }

    @Test
    fun `qualified execution envelopes should reject a foreign source interpretation`() {
        val semantics = SourceSemantics(SourceFormat.IR).resolve()
        val foreign = SourceSemantics(SourceFormat.SCHEMA).resolve()
        val open = OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(SolveStats.EMPTY))
            .withSourceSemantics(semantics)
        val quadratic = QuadraticOptimizationExecution(
            QuadraticOptimizationResult.Unknown(null, TerminationReason.Cancelled, ObjectiveSense.MINIMIZE,
                SolveStats.EMPTY), PolynomialTheoryStats(), 0, 0,
        ).withSourceSemantics(semantics)

        assertFailsWith<IllegalArgumentException> { open.withSourceSemantics(foreign) }
        assertFailsWith<IllegalArgumentException> { quadratic.withSourceSemantics(foreign) }
        assertSame(semantics, open.semantics)
        assertSame(semantics, quadratic.semantics)
    }

    @Test
    fun `a cancelled direct minimizer should retain its effective declaration defaults`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) (assert (> x y))",
            semanticOverrides = SemanticOverrides(undeclaredIntegers = BoundsOverride(
                lower = BoundOverride.Value(2L),
            )),
        ).model
        val minimizer = OpenTheoryMinimizer(source, LinearObjective(intCoefficients = longArrayOf(1, 0)))

        val result = minimizer.minimize(TheoryParams(cancellation = ExecutionControl { true }))

        assertIs<OpenTheoryOptimum.Bounded>(result)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `linear source execution should retain policy without inventing a checked claim`() {
        val source = admitSmt(
            "(declare-const x Int) (declare-const y Int) (assert (> x y))",
            semanticOverrides = SemanticOverrides(undeclaredIntegers = BoundsOverride(
                lower = BoundOverride.Value(2L),
            )),
        ).model
        val scope = SourceScope(SourceRevision("linear-source", "klause-ir-exact-v1"),
            objective = SourceObjective("x", ObjectiveSense.MINIMIZE))
        val context = assertNotNull(source.sourceProofContext(scope,
            LinearObjective(intCoefficients = longArrayOf(1, 0)))).withLinearAuthority()

        val result = OpenTheoryPipeline.optimizeLinear(context, TheoryParams(cancellation = ExecutionControl { true }))

        assertSame(source.semantics, result.semantics)
        assertSame(scope, result.scope)
        assertNull(result.terminal)
        assertNull(result.bound)
        assertNull(result.incumbent)
    }

    @Test
    fun `qualifying an open optimum should preserve its point and checked linear result`() {
        val semantics = SourceSemantics(SourceFormat.IR).resolve()
        val point = Sample(booleanArrayOf(), longArrayOf(2))
        val assignment = OpenTheoryAssignment.Difference(point)
        val scope = SourceScope(SourceRevision("retained-context", "klause-ir-exact-v1"))
        val linear = LinearOptimizationResult(scope, null, null, point, BigFraction.ofLong(2),
            TerminationReason.BudgetExhausted, SolveStats.EMPTY, semantics)
        val native = OpenTheoryOptimum.Bounded(assignment, BigFraction.ofLong(2), TerminationReason.BudgetExhausted,
            SolveStats.EMPTY, linear, semantics = null)

        val result = assertIs<OpenTheoryOptimum.Bounded>(native.withSourceSemantics(semantics))

        assertSame(semantics, result.semantics)
        assertSame(assignment, result.incumbent)
        assertSame(linear, result.linearResult)
        assertSame(point, result.linearResult?.incumbent)
        assertNull(point.semantics)
    }

    @Test
    fun `an open optimum should reject a foreign checked linear interpretation`() {
        val semantics = SourceSemantics(SourceFormat.IR).resolve()
        val linear = LinearOptimizationResult(
            SourceScope(SourceRevision("foreign-context", "klause-ir-exact-v1")), null, null, null, null,
            TerminationReason.Cancelled, SolveStats.EMPTY, semantics,
        )
        val result = OpenTheoryOptimum.Bounded(null, null, TerminationReason.Cancelled, SolveStats.EMPTY,
            linear, semantics = null)

        assertFailsWith<IllegalArgumentException> {
            result.withSourceSemantics(SourceSemantics(SourceFormat.SMTLIB).resolve())
        }

        assertSame(linear, result.linearResult)
    }
}
