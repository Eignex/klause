package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.theory.OpenTheoryRequest
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class OpenTheoryRequestTest {

    @Test
    fun `ordinary real optimization should certify a free improving ray`() {
        val model = realProblem(
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))

        val execution = assertIs<OpenTheoryExecution.Optimize>(OpenTheoryPipeline.execute(request))

        assertIs<OpenTheoryOptimum.Unbounded>(execution.result)
        assertTrue(assertNotNull(execution.evidence.recessionDirection).single() < BigFraction.ZERO)
    }

    @Test
    fun `a ray should move its integer columns by whole steps`() {
        val model = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(10.0), LinearOp.GE, 0.0),
            intBounds = nonnegativeInteger(),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val request = OpenTheoryRequest(model, LinearObjective(intCoefficients = longArrayOf(-1)))

        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.MIXED)) {
            val execution = assertIs<OpenTheoryExecution.Optimize>(
                OpenTheoryPipeline.execute(request, TheoryParams(openWorkLimit = 1000, maxFlips = 0), engine),
            )

            val (real, integer) = assertNotNull(execution.evidence.recessionDirection)
            assertTrue(integer.isInteger && integer > BigFraction.ZERO)
            assertTrue(real * BigFraction.ofLong(10) >= integer)
        }
    }

    @Test
    fun `exact declarative rows should keep constant objective authority without finite propagation`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val row = ExactSearchRow.of(intArrayOf(Term.ofRealVar(0)), listOf(third), LinearOp.EQ, BigFraction.ONE)
        val model = realProblem(row)
        val request = OpenTheoryRequest(model, LinearObjective(constant = 7))

        val result = assertIs<OpenTheoryExecution.Optimize>(OpenTheoryPipeline.execute(request)).result

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals(BigFraction.ofLong(7), optimum.value)
        assertEquals("3", optimum.assignment.realValue(0))
    }

    @Test
    fun `preparation should read a maximized objective in minimize sense`() {
        // Reading the raw +1 coefficient as minimize would let dual fixing pin x at 0.
        val openUpper = Bits(1).also { it.set(0) }
        val model = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, openUpper),
            factors = arrayOf<Factor>(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7)),
        )
        val request = OpenTheoryRequest(
            model = model,
            objective = LinearObjective(intCoefficients = longArrayOf(1L)),
            maximize = true,
        )

        val preparation = OpenTheoryPipeline.prepare(request)

        assertEquals(7L, preparation.model.intBounds.upper(0))
    }

    private fun openBelow(): Problem {
        val openLower = Bits(1).also { it.set(0) }
        return Problem(
            numBoolVars = 1,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(7), openLower, null),
            factors = arrayOf<Factor>(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 7)),
        )
    }

    @Test
    fun `a Boolean objective should admit source bound complete descent`() {
        val objective = LinearObjective(boolWeights = longArrayOf(1L), intCoefficients = longArrayOf(-1L))

        val request = OpenTheoryRequest(openBelow(), objective)

        val result = assertIs<OpenTheoryExecution.Optimize>(OpenTheoryPipeline.execute(request)).result

        assertEquals("-7", assertIs<OpenTheoryOptimum.Optimal>(result).value.toString())
    }
}
