package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.realProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryResource
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.minimize
import com.eignex.klause.solver.pipeline.polynomial.optimize
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.util.ExecutionControl
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class AffineOptimizationExecutionResourceTest(private val stop: String, private val affine: Boolean) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0} affine={1}")
        fun variants(): List<Array<Any>> = listOf("work", "timeout", "cancelled", "dense").flatMap { stop ->
            listOf(true, false).map { arrayOf<Any>(stop, it) }
        }
    }

    @Test
    fun `affine representation should preserve the incomplete reason and native allowance`() {
        val source = realProblem(
            Product.real(0, 0, 1),
            realLower = doubleArrayOf(0.0, 2.0),
            realUpper = doubleArrayOf(2.0, 2.0),
        )
        val params = when (stop) {
            "work" -> PolynomialTheoryParams(maximumWork = 0)
            "timeout" -> PolynomialTheoryParams(timeout = ExecutionControl { true })
            "cancelled" -> PolynomialTheoryParams(cancellation = ExecutionControl { true })
            else -> PolynomialTheoryParams(maximumDenseCoefficients = 1)
        }

        val execution = if (affine) {
            OpenTheoryPipeline.optimize(
                source.pipelineRequest(),
                LinearObjective(realCoefficients = doubleArrayOf(1.0)),
                params,
                FiniteEngine.BACKTRACK,
            )
        } else {
            OpenTheoryPipeline.minimize(
                source.pipelineRequest(),
                QuadraticObjectiveSpec(
                    listOf(
                        QuadraticObjectiveTerm(SemanticRational.ONE, QuadraticVariable.Real(SourceRealId(0))),
                    ),
                ),
                params,
                FiniteEngine.BACKTRACK,
            )
        }

        val result = assertIs<QuadraticOptimizationResult.Unknown>(execution.result)
        val reason = when (stop) {
            "timeout" -> TerminationReason.Timeout
            "cancelled" -> TerminationReason.Cancelled
            else -> TerminationReason.BudgetExhausted
        }
        assertEquals(reason, result.reason)
        if (stop == "dense") {
            assertEquals(PolynomialTheoryResource.DenseCoefficients, execution.resource)
        } else {
            assertEquals(0L, execution.nativeWork)
        }
    }
}
