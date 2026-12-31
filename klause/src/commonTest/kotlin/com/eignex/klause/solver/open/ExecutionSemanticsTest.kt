package com.eignex.klause.solver.open

import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.sourceProofContext
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.optimizeLinear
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
        val assignment = OpenTheoryAssignment.Sampled(point)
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
