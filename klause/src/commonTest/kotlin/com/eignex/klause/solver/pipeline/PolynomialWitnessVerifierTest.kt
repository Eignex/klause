package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class PolynomialWitnessVerifierTest {
    @Test
    fun `private native witness should transfer to its containing invocation`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 2)),
            factors = arrayOf(Product.mixed(0, 0, 0)),
            numRealVars = 1,
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )
        val plan = source.preparePolynomialExecutionPlan()
        val model = assertNotNull(plan.polynomialModel)
        val containing = EngineInvocation(plan, ModelIdentity.of(source))
        val params = PolynomialStrategyParams(assumptions = Assumptions(ints = mapOf(0 to 1L)))
        val producer = EngineInvocation(plan, ModelIdentity.of(source), sourceAssumptions = params.assumptions)
        val point = model.service.invocation().use { native ->
            assertIs<SolveResult.Sat>(
                NonlinearRealWorkerAdapter.Polynomial(model, native, params, producer, ExecutionControl.Never)
                    .solve(FiniteEngine.BACKTRACK),
            ).assignment
        }

        val checked = polynomialWitnessVerifier(containing, ExecutionControl.Never).verify(Candidate(point, null))

        assertIs<Verification.Accepted<*, *>>(checked)
    }

    @Test
    fun `native witness from another prepared invocation should be rejected`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 2)),
            factors = arrayOf(Product.mixed(0, 0, 0)),
            numRealVars = 1,
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )
        val plan = source.preparePolynomialExecutionPlan()
        val model = assertNotNull(plan.polynomialModel)
        val producer = EngineInvocation(plan, ModelIdentity.of(source))
        val point = model.service.invocation().use { native ->
            assertIs<SolveResult.Sat>(
                NonlinearRealWorkerAdapter.Polynomial(
                    model,
                    native,
                    PolynomialStrategyParams(),
                    producer,
                    ExecutionControl.Never,
                ).solve(FiniteEngine.BACKTRACK),
            ).assignment
        }
        val consumer = EngineInvocation(source.prepareExecutionPlan(), ModelIdentity.of(source))

        val checked = polynomialWitnessVerifier(consumer, ExecutionControl.Never).verify(Candidate(point, null))

        assertIs<Verification.Rejected>(checked)
    }

    @Test
    fun `native witness violating consumer pins should be rejected`() {
        val source = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 2)),
            factors = arrayOf(Product.mixed(0, 0, 0)),
            numRealVars = 1,
            realLower = doubleArrayOf(1.0),
            realUpper = doubleArrayOf(1.0),
        )
        val plan = source.preparePolynomialExecutionPlan()
        val model = assertNotNull(plan.polynomialModel)
        val producer = EngineInvocation(plan, ModelIdentity.of(source))
        val point = model.service.invocation().use { native ->
            assertIs<SolveResult.Sat>(
                NonlinearRealWorkerAdapter.Polynomial(
                    model,
                    native,
                    PolynomialStrategyParams(),
                    producer,
                    ExecutionControl.Never,
                ).solve(FiniteEngine.BACKTRACK),
            ).assignment
        }
        val consumer = EngineInvocation(
            plan,
            ModelIdentity.of(source),
            sourceAssumptions = Assumptions(ints = mapOf(0 to 0L)),
        )

        val checked = polynomialWitnessVerifier(consumer, ExecutionControl.Never).verify(Candidate(point, null))

        assertIs<Verification.Rejected>(checked)
    }
}
