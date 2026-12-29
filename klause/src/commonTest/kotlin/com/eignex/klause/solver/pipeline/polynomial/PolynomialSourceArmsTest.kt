package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.formats.smtlib.SmtLibProblem
import com.eignex.klause.formats.smtlib.admitAssertions
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertQuadratic
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.ExecutionSetting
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

class PolynomialSourceArmsTest {
    @Test
    fun `a session refutation should refute a problem of real products`() {
        val script = admitAssertions("(> a 0.0)", "(< b 0.0)", "(>= (* a b) 0.0)", reals = "a b")

        assertIs<SolveResult.Unsat>(script.decideByArms())
    }

    @Test
    fun `the purely real nonlinear logic should be decided by the session`() {
        val script = admitSmt(
            "(set-logic QF_NRA) (declare-const a Real) (declare-const b Real) " +
                "(assert (> a 0.0)) (assert (< b 0.0)) (assert (>= (* a b) 0.0)) (check-sat)",
        )

        assertIs<SolveResult.Unsat>(script.decideByArms())
    }

    @Test
    fun `a session model of real products should be completed to an exact witness`() {
        val script = admitAssertions("(= (* 2.0 a) 1.0)", "(= (* a b) 0.75)", reals = "a b")

        val sample = assertIs<SolveResult.Sat>(script.decideByArms()).assignment

        val values = assertNotNull(sample.algebraicReals)
        assertEquals(BigFraction.of(3L, 2L), values[script.realVarNames.getValue("b")].rational)
    }

    @Test
    fun `a point the polynomial problem refutes should give no answer`() {
        val square = admitAssertions("(= (* x x) 4.0)", reals = "x")

        assertIs<SolveResult.Sat>(square.decideByArms(armsAt("2.0")))
        assertIs<SolveResult.Unknown>(square.decideByArms(armsAt("3.0")))
    }

    @Test
    fun `a polynomial solve should run the session beside its engines`() {
        val script = admitAssertions("(= (* 2.0 a) 1.0)", "(= (* a b) 0.75)", reals = "a b")

        assertEquals(script.armCount(sourceArm = false) + 1, script.armCount(sourceArm = true))
    }

    @Test
    fun `a quadratic minimization should run the session beside its engines`() {
        val script = admitSmt(
            "(declare-const a Real) (declare-const b Real) (assert (= (* 2.0 a) 1.0)) (assert (= (* a b) 0.75)) " +
                "(minimize (* b b))",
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

        assertEquals(BigFraction.of(9L, 4L), withArm.incumbent.value.rational)
        assertEquals(plain.stats.portfolio.arms.size + 1, withArm.stats.portfolio.arms.size)
    }

    @Test
    fun `each independent block of a polynomial solve should run a session of its own`() {
        val script = admitAssertions(
            "(= (* 2.0 a) 1.0)", "(= (* a b) 0.75)", "(= (* 2.0 c) 1.0)", "(= (* c d) 0.75)", reals = "a b c d",
        )

        assertEquals(script.armCount(sourceArm = false) + 2, script.armCount(sourceArm = true))
    }

    // The arms of another script over the same column, whose only model is at [value].
    private fun armsAt(value: String): List<SourceSolveArm> =
        admitAssertions("(= x $value)", reals = "x").source.solveArms.take(1)

    // The verdict of the arms alone over the polynomial problem of this script.
    private fun SmtLibProblem.decideByArms(arms: List<SourceSolveArm> = source.solveArms.take(1)): SolveResult? {
        val invocation = prepareSource(source)
        val request = assertIs<SourceProblemRoute.Polynomial>(invocation.route).request
        val plan = request.preparedPlan
        val model = request.resolvedModel()
        val params = PolynomialTheoryParams()
        val factory = PolynomialStrategyAdapters(
            plan, model, PolynomialInvocationScope(model.service, params), params.strategy, ExecutionControl.Never,
            parallelism = 1, sourceArms = arms,
        ).sourceFactories(0, EngineInvocation(plan, ModelIdentity.of(model.source))).single()
        val slot = PortfolioWorkerSlot(0, 0L, ExecutionControl.Never, null, 1, setOf(0))
        return factory.materialize(plan, slot).use { worker ->
            assertNotNull(worker.newResumableSolve()).use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }
        }
    }

    private fun SmtLibProblem.armCount(sourceArm: Boolean): Int = armCount(ExecutionOption.sourceArm(sourceArm))

    private fun SmtLibProblem.armCount(vararg settings: ExecutionSetting<*>): Int {
        val request = SourceExecutionRequest(
            prepareSource(source, engine = FiniteEngine.MIXED),
            executionOptions = ExecutionOptions(*settings),
            presolveConfig = PresolveConfig.NONE,
        )
        val result = assertPolynomial(SourceSetup.execute(request))
        return assertIs<OpenTheoryResult.Sat>(result).stats.portfolio.arms.size
    }
}
