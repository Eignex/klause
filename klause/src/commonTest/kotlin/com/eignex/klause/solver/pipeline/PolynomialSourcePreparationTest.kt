package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.ReconstructedPolynomialIncumbent
import com.eignex.klause.solver.pipeline.polynomial.afterSourcePreparation
import com.eignex.klause.solver.pipeline.polynomial.prepareSource
import com.eignex.klause.solver.pipeline.polynomial.publishSource
import com.eignex.klause.solver.pipeline.polynomial.reconstructSource
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame

class PolynomialSourcePreparationTest {
    @Test
    fun `factor backed polynomial preparation should rebuild after removing a dependent real equality`() {
        val source = source()
        val request = source.pipelineRequest()

        val prepared = request.prepareSource(PresolveConfig.parse("off,+dependent-rows"), null,
            ExecutionControl.Never, ExecutionControl.Never, null)
        val rebuilt = assertNotNull(request.afterSourcePreparation(prepared, ExecutionControl.Never))

        assertEquals(3, prepared.problem.factors.size)
        assertSame(source, prepared.source)
        assertSame(prepared.problem, rebuilt.preparedPlan.originalSource)
    }

    @Test
    fun `an accepted rebuilt incumbent should survive exhausted publication work`() {
        val request = source(Product.real(0, 1, 0)).pipelineRequest()
        val prepared = request.prepareSource(PresolveConfig.parse("off,+dependent-rows"), null,
            ExecutionControl.Never, ExecutionControl.Never, null)
        val rebuilt = assertNotNull(request.afterSourcePreparation(prepared, ExecutionControl.Never))
        val algebraic = AlgebraicArithmetic()
        val zero = algebraic.rational(BigFraction.ZERO)
        val one = algebraic.rational(BigFraction.ONE)
        val reduced = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0, 1.0, 1.0),
            algebraicReals = listOf(zero, one, one))
        val candidate = QuadraticIncumbent(reduced, zero)
        val params = PolynomialTheoryParams()
        val checked = assertNotNull(rebuilt.reconstructSource(candidate, params, ExecutionControl.Never))
        val accepted = ReconstructedPolynomialIncumbent(reduced, QuadraticIncumbentPublication(1, checked))
        val terminal = QuadraticOptimizationResult.BestFound(candidate, null, TerminationReason.BudgetExhausted,
            ObjectiveSense.MINIMIZE, SolveStats.EMPTY)
        val exhausted = QuadraticNativeScope(params.copy(maximumWork = 0), concurrent = false)

        val published = rebuilt.publishSource(terminal, params, exhausted.polynomial, accepted = accepted)

        assertSame(checked.sample, assertIs<QuadraticOptimizationResult.BestFound>(published).incumbent.sample)
    }

    private fun source(product: Product = Product.real(0, 0, 1)): Problem =
        Problem(0, 0, emptyArray(), arrayOf<Factor>(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 1.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 2.0),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 2), doubleArrayOf(1.0, -1.0), LinearOp.EQ, -1.0),
            product,
        ), numRealVars = 3, realLower = DoubleArray(3) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(3) { Double.POSITIVE_INFINITY })
}
