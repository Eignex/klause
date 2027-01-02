package com.eignex.klause.solver.theory
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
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
    fun `qualifying an open optimum should preserve its point`() {
        val semantics = SourceSemantics(SourceFormat.IR).resolve()
        val point = Sample(booleanArrayOf(), longArrayOf(2))
        val assignment = OpenTheoryAssignment.Sampled(point)
        val native = OpenTheoryOptimum.Bounded(assignment, BigFraction.ofLong(2), TerminationReason.BudgetExhausted,
            SolveStats.EMPTY)

        val result = assertIs<OpenTheoryOptimum.Bounded>(native.withSourceSemantics(semantics))

        assertSame(semantics, result.semantics)
        assertSame(assignment, result.incumbent)
        assertNull(point.semantics)
    }
}
