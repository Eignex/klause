package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.plan.FiniteEngine
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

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
