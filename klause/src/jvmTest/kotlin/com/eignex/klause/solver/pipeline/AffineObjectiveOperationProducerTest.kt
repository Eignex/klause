package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.QuadraticEngineSource
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.evidence.sourceCondition
import com.eignex.klause.solver.evidence.sourceResultCapture
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.affineOperation
import com.eignex.klause.solver.pipeline.polynomial.optimize
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class AffineObjectiveOperationProducerTest(private val engine: FiniteEngine, private val sense: ObjectiveSense) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0} {1}")
        fun variants(): List<Array<Any>> = listOf(FiniteEngine.BACKTRACK, FiniteEngine.MIXED)
            .flatMap { engine -> ObjectiveSense.entries.map { arrayOf<Any>(engine, it) } }
    }

    private val source = realProblem(
        Product.real(0, 0, 1),
        numBoolVars = 1,
        intDomains = arrayOf(IntDomain(0, 1)),
        realLower = doubleArrayOf(-1.0, 0.0),
        realUpper = doubleArrayOf(1.0, 1.0),
    )
    private val objective = LinearObjective(constant = 7, realCoefficients = doubleArrayOf(0.0, 1.0))
    private val pins = Assumptions.None.withBool(0, true).withInt(0, 1)
    private val request = source.pipelineRequest()
    private val revision = SourceRevision("affine-producer", "klause-ir-exact-v1")

    private fun capture(objective: LinearObjective = this.objective) = assertNotNull(
        request.affineOperation(objective, sense).preparedPlan.sourceResultCapture(revision, pins, "cost"),
    )

    private fun optimize(): QuadraticOptimizationResult.Optimal {
        val params = PolynomialTheoryParams(
            maximumWork = 200000,
            strategy = PolynomialStrategyParams(
                assumptions = pins,
                localSearch = LocalSearchParams(maxFlips = 1, randomSeed = 17),
                alnsIterations = 1,
            ),
        )
        return assertIs(OpenTheoryPipeline.optimize(request, objective, params, engine, sense).result)
    }

    @Test
    fun `a completed affine objective should keep its original invocation`() {
        val capture = capture()
        val result = optimize()
        val invocation = assertNotNull(result.certificate.invocation)

        assertSame(source, assertIs<QuadraticEngineSource.ExactIr>(invocation.source).problem)
        assertSame(objective, invocation.affineObjective)
        assertEquals(objective.toQuadraticObjectiveSpec(), invocation.objective)
        assertEquals(sense, invocation.sense)
        assertEquals(pins.sourceCondition(), invocation.condition)
        assertTrue(capture.accepts(invocation))
    }

    @Test
    fun `source recapture should preserve the producer derivation`() {
        val capture = capture()
        val result = optimize()
        val invocation = assertNotNull(result.certificate.invocation)

        val captured = assertIs<QuadraticOptimizationResult.Optimal>(capture.quadratic(result, "source-operation"))

        assertNotNull(result.certificate.derivation)
        assertSame(result.certificate.derivation, captured.certificate.derivation)
        assertSame(invocation, captured.certificate.invocation)
        assertEquals(capture.context.scope, assertNotNull(captured.evidence).scope)
    }

    @Test
    fun `an equal shaped replacement affine objective should not recapture an old producer`() {
        val capture = capture()
        val result = optimize()
        val invocation = assertNotNull(result.certificate.invocation)

        val replacement = capture(objective.copy())

        assertFalse(replacement.accepts(invocation))
        assertSame(result, replacement.quadratic(result, "replacement-operation"))
    }

    @Test
    fun `weaker caller assumptions should not recapture an old producer`() {
        val capture = capture()
        val result = optimize()
        val invocation = assertNotNull(result.certificate.invocation)

        val weaker = assertNotNull(
            request.affineOperation(objective, sense).preparedPlan
                .sourceResultCapture(revision, objectiveIdentity = "cost"),
        )

        assertFalse(weaker.accepts(invocation))
        assertSame(result, weaker.quadratic(result, "weaker-operation"))
    }

    @Test
    fun `a mismatched normalized objective should not bind an affine operation`() {
        val capture = capture()

        val differentView = request.affineOperation(objective, sense).preparedPlan.quadraticEngineInvocation(
            objective.copy(constant = 13).toQuadraticObjectiveSpec(),
            sense,
            pins,
        )

        assertTrue(differentView == null || !capture.accepts(differentView))
    }

    @Test
    fun `an opposite objective direction should not bind an affine operation`() {
        val capture = capture()

        val opposite = if (sense == ObjectiveSense.MINIMIZE) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
        val differentView = request.affineOperation(objective, sense).preparedPlan.quadraticEngineInvocation(
            objective.toQuadraticObjectiveSpec(),
            opposite,
            pins,
        )

        assertTrue(differentView == null || !capture.accepts(differentView))
    }

    @Test
    fun `unrepresentable affine metadata should supply no affine binding`() {
        val invalid = objective.copy(realCoefficients = doubleArrayOf(0.0, Double.NaN))

        val invocation = assertNotNull(
            request.affineOperation(invalid, sense).preparedPlan.quadraticEngineInvocation(
                objective.toQuadraticObjectiveSpec(),
                sense,
                pins,
            ),
        )

        assertEquals(null, invocation.affineObjective)
    }
}
