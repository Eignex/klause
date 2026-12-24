package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.pipeline.polynomial.NonlinearRealWorkerAdapter
import com.eignex.klause.solver.pipeline.polynomial.polynomialWitnessVerifier
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class PolynomialWitnessVerifierTest {
    private val source = realProblem(
        Product.mixed(0, 0, 0),
        intDomains = arrayOf(IntDomain(0, 2)),
        realLower = doubleArrayOf(1.0),
        realUpper = doubleArrayOf(1.0),
    )
    private val plan = source.preparePolynomialExecutionPlan()

    @Test
    fun `private native witness should transfer to its containing invocation`() {
        val containing = EngineInvocation(plan, ModelIdentity.of(source))
        val params = PolynomialStrategyParams(assumptions = Assumptions(ints = mapOf(0 to 1L)))
        val producer = EngineInvocation(plan, ModelIdentity.of(source), sourceAssumptions = params.assumptions)
        val point = nativeWitness(producer, params)

        assertIs<Verification.Accepted<*, *>>(verify(containing, point))
    }

    @Test
    fun `native witness from another prepared invocation should be rejected`() {
        val producer = EngineInvocation(plan, ModelIdentity.of(source))
        val point = nativeWitness(producer)
        val consumer = EngineInvocation(source.prepareExecutionPlan(), ModelIdentity.of(source))

        assertIs<Verification.Rejected>(verify(consumer, point))
    }

    @Test
    fun `native witness violating consumer pins should be rejected`() {
        val producer = EngineInvocation(plan, ModelIdentity.of(source))
        val point = nativeWitness(producer)
        val consumer = EngineInvocation(
            plan,
            ModelIdentity.of(source),
            sourceAssumptions = Assumptions(ints = mapOf(0 to 0L)),
        )

        assertIs<Verification.Rejected>(verify(consumer, point))
    }

    private fun nativeWitness(
        producer: EngineInvocation,
        params: PolynomialStrategyParams = PolynomialStrategyParams(),
    ): Sample {
        val model = assertNotNull(plan.polynomialModel)
        return model.service.invocation().use { native ->
            assertIs<SolveResult.Sat>(
                NonlinearRealWorkerAdapter.Polynomial(model, native, params, producer, ExecutionControl.Never)
                    .solve(FiniteEngine.BACKTRACK),
            ).assignment
        }
    }

    private fun verify(consumer: EngineInvocation, point: Sample) =
        polynomialWitnessVerifier(consumer, ExecutionControl.Never).verify(Candidate(point, null))
}
