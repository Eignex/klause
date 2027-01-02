package com.eignex.klause.solver.open
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.theory.OpenTheoryRequest
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourceIncumbentPublicationTest {
    private fun optimize(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine = FiniteEngine.BACKTRACK,
        cores: Int = 1,
        onAccepted: ((SourceIncumbentPublication) -> Unit)? = null,
    ) = assertIs<OpenTheoryExecution.Optimize>(
        OpenTheoryPipeline.execute(request, params, engine, cores, onAccepted),
    )

    @Test
    fun `maximized heuristic receipts should restore the original objective direction`() {
        val model = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val observed = mutableListOf<SourceIncumbentPublication>()

        val result = assertIs<OpenTheoryExecution.Optimize>(
            OpenTheoryPipeline.searchWithoutTheory(
                OpenTheoryRequest(model, objective.negated(), maximize = true).preparedPlan,
                TheoryParams(openWorkLimit = 1000, maxFlips = 12),
                objective,
                FiniteEngine.LOCAL_SEARCH,
                maximize = true,
                onAccepted = observed::add,
            ),
        )

        val receipt = assertNotNull(result.acceptedIncumbent)
        assertSame(observed.single(), receipt)
        assertEquals(SourceValue.Rational(BigFraction.ofLong(3).reciprocal()), receipt.value)
        assertIs<OpenTheoryOptimum.Bounded>(result.result)
    }

    @Test
    fun `strict limit should keep an accepted interior point rather than its boundary value`() {
        val model = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0, strict = true),
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(1.0),
        )
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val observed = mutableListOf<SourceIncumbentPublication>()

        val result = optimize(request, TheoryParams(openWorkLimit = 1000), onAccepted = observed::add)

        val receipt = assertNotNull(result.acceptedIncumbent)
        assertSame(observed.last(), receipt)
        val value = assertIs<SourceValue.Rational>(receipt.value).value
        assertTrue(value > BigFraction.ZERO && value <= BigFraction.ONE)
        assertEquals(receipt.sample.exactReals?.single(), value)
        assertIs<OpenTheoryOptimum.Bounded>(result.result)
    }

    @Test
    fun `successive maximized improvements should keep their installation order`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)), maximize = true)
        val observed = mutableListOf<SourceIncumbentPublication>()

        val result = optimize(request, TheoryParams(openWorkLimit = 1000, maxFlips = 0), onAccepted = observed::add)

        assertEquals(List(observed.size) { it + 1L }, observed.map { it.version })
        val values = observed.map { assertIs<SourceValue.Rational>(it.value).value }
        assertTrue(values.size > 1 && values.zipWithNext().all { (worse, better) -> worse < better })
        assertEquals(BigFraction.ofLong(2), values.last())
        assertSame(observed.last(), result.acceptedIncumbent)
    }

    @Test
    fun `publication cancellation should propagate and leave a later invocation independent`() {
        val model = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val params = TheoryParams(openWorkLimit = 1000, maxFlips = 0)
        val failure = CancellationException("publication failed")

        val thrown = assertFailsWith<CancellationException> {
            OpenTheoryPipeline.execute(request, params, FiniteEngine.MIXED, 2, onAccepted = { throw failure })
        }
        val later = optimize(request, params, FiniteEngine.MIXED, cores = 2)

        assertSame(failure, thrown)
        assertEquals(1L, assertNotNull(later.acceptedIncumbent).version)
        assertIs<OpenTheoryOptimum.Optimal>(later.result)
    }
}
