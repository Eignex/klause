package com.eignex.klause.solver.open

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertNull
import kotlin.test.assertSame

class OpenTheoryExecutionTest {
    private val point = Sample(booleanArrayOf(), longArrayOf(1))
    private val receipt = SourceIncumbentPublication(1, point, SourceValue.Rational(BigFraction.ONE))
    private val optimum =
        OpenTheoryOptimum.Optimal(OpenTheoryAssignment.Sampled(point), BigFraction.ONE, SolveStats.EMPTY)
    private val execution = OpenTheoryExecution.Optimize(optimum, OpenEvidence(publication = receipt))

    @Test
    fun `copying an optimization should retain the accepted source point`() {
        assertSame(receipt, execution.copy().acceptedIncumbent)
    }

    @Test
    fun `replacing the verdict should discard evidence from the original solve`() {
        val replacement = OpenTheoryOptimum.Infeasible(SolveStats.EMPTY)

        assertNull(execution.copy(result = replacement).acceptedIncumbent)
    }

    @Test
    fun `changing source semantics should discard evidence from the original solve`() {
        assertNull(execution.copy(semantics = defaultIrSemantics).acceptedIncumbent)
    }
}
