package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibProblem
import com.eignex.klause.formats.smtlib.admitAssertions
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.formats.smtlib.integerSource
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertQuadratic
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.QuadraticSourceSearch
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class NonlinearIntegerPortfolioSourceArmTest {
    @Test
    fun `a session refutation should refute a problem of integer products`() {
        val script = admitAssertions("(= (* x x) 2)", ints = "x")

        assertIs<SolveResult.Unsat>(script.decideByArm())
    }

    @Test
    fun `a script attached as a formula should be decided by the session`() {
        val text = "(declare-const x Int) (assert (<= 3037000500 x 3037000501)) (assert (= (* x x) 1))"
        val base = admitSmt(text)
        val formula = SmtLibPolynomial.parse(text).integerSource()
        val attached = SourceAttachment(formula, ProblemSettings()).withSolveArms(base.source.solveArms)
        val script = base.copy(source = attached)
        assertNull(script.source.factorProblem)

        assertIs<SolveResult.Unsat>(script.decideByArm())
    }

    @Test
    fun `a session model of integer products should be completed to a witness`() {
        val script = admitAssertions("(>= x 2)", "(>= y 2)", "(= (* x y) 15)", ints = "x y")

        val sample = assertIs<SolveResult.Sat>(script.decideByArm()).assignment

        val (x, y) = listOf("x", "y").map { sample.intValue(script.intVarNames.getValue(it)) }
        assertEquals(setOf(3L, 5L), setOf(x, y))
    }

    @Test
    fun `a point the integer problem refutes should give no answer`() {
        val square = admitAssertions("(= (* x x) 4)", ints = "x")

        assertIs<SolveResult.Sat>(square.decideByArm(armAt(2)))
        assertIs<SolveResult.Unknown>(square.decideByArm(armAt(3)))
    }

    @Test
    fun `an integer polynomial solve should run the session beside its engines`() {
        val script = admitAssertions("(>= x 2)", "(>= y 2)", "(= (* x y) 15)", ints = "x y")

        assertEquals(script.armCount(sourceArm = false) + 1, script.armCount(sourceArm = true))
    }

    @Test
    fun `an integer quadratic minimization should run the session beside its engines`() {
        val script = admitSmt(
            "(declare-const x Int) (declare-const y Int) (assert (>= x 2)) (assert (>= y 2)) " +
                "(assert (= (* x y) 15)) (minimize (* x x))",
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(script.source, FiniteEngine.MIXED, assertNotNull(script.quadraticObjective)),
        )

        val (plain, withArm) = listOf(false, true).map { sourceArm ->
            val options = ExecutionOptions(ExecutionOption.sourceArm(sourceArm))
            val execution = assertQuadratic(
                SourceSetup.execute(SourceExecutionRequest(invocation, executionOptions = options)),
            )
            assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        }

        assertEquals(BigFraction.ofLong(9L), withArm.incumbent.value.rational)
        assertEquals(plain.stats.portfolio.arms.size + 1, withArm.stats.portfolio.arms.size)
    }

    @Test
    fun `a session alone should settle a quadratic objective over integers`() {
        val script = admitSmt("(declare-const x Int) (assert (>= x 0)) (assert (>= (* x x) 5)) (minimize (* x x))")
        val objective = assertNotNull(script.quadraticObjective)
        val invocation = prepareSource(script.source, boundCancellation = ExecutionControl { true })
        val request = assertIs<SourceProblemRoute.IntegerPolynomial>(invocation.route).request
        val plan = request.preparedPlan.withObjective(objective, ObjectiveSense.MINIMIZE)
        val completion = NonlinearIntegerInvocation(request, NonlinearIntegerTheoryParams(), FiniteEngine.BACKTRACK)
            .pointCompletion()
        val search = QuadraticSourceSearch(
            "session",
            ModelIdentity.of(plan.originalSource, objective),
            assertNotNull(plan.quadraticEngineInvocation(objective, ObjectiveSense.MINIMIZE, Assumptions.None)),
            AlgebraicArithmetic(),
            QuadraticNativeScope(PolynomialTheoryParams()),
            accepted = { null },
        ) { pool -> script.source.solveArms.first().minimize(TheoryParams(), completion, pool) }

        search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { } }

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(search.completion)
        assertEquals(BigFraction.ofLong(9L), optimum.incumbent.value.rational)
    }

    // The arm of another script over the same column, whose only model is at [value].
    private fun armAt(value: Int): SourceSolveArm =
        admitAssertions("(= x $value)", ints = "x").source.solveArms.first()

    // The verdict of the arm alone, whose points branch and bound completes in the integer problem of this script.
    private fun SmtLibProblem.decideByArm(arm: SourceSolveArm = source.solveArms.first()): SolveResult? {
        val invocation = prepareSource(source, boundCancellation = ExecutionControl { true })
        val request = assertIs<SourceProblemRoute.IntegerPolynomial>(invocation.route).request
        val engine = NonlinearIntegerInvocation(request, NonlinearIntegerTheoryParams(), FiniteEngine.BACKTRACK)
        return arm.open(TheoryParams(), engine.pointCompletion())
            .use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }
    }

    private fun SmtLibProblem.armCount(sourceArm: Boolean): Int {
        val request = SourceExecutionRequest(
            prepareSource(source, engine = FiniteEngine.MIXED),
            executionOptions = ExecutionOptions(ExecutionOption.sourceArm(sourceArm)),
        )
        val result = assertPolynomial(SourceSetup.execute(request))
        return assertIs<OpenTheoryResult.Sat>(result).stats.portfolio.arms.size
    }
}
