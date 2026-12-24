package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LinearNeighborhoodInvocationTest {
    @Test
    fun `linear real strategies should keep the same exact source witness`() {
        val source = realProblem(realRow(intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 1.0))
        val request = OpenTheoryRequest(source)
        val params = TheoryParams(openWorkLimit = 1000, maxFlips = 20, randomSeed = 17, alnsIterations = 2)

        val engines = listOf(FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED)
        for (engine in engines) {
            val result = assertIs<OpenTheoryExecution.Satisfy>(
                OpenTheoryPipeline.execute(request, params, engine),
            ).result

            assertEquals("1/3", assertIs<OpenTheoryResult.Sat>(result, "$engine: $result").assignment.realValue(0))
            if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
                assertTrue(result.stats.ls.moves.sum > 0, "$engine: ${result.stats}")
            }
        }
    }

    @Test
    fun `open integer repair should search coupled coordinates without changing source domains`() {
        val source = Problem(
            0,
            intBounds = openBounds(2),
            factors = arrayOf(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 4)),
        )
        val request = OpenTheoryRequest(source)
        val params = TheoryParams(openWorkLimit = 1000, maxFlips = 30, randomSeed = 17)

        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
            val result = assertIs<OpenTheoryExecution.Satisfy>(
                OpenTheoryPipeline.execute(request, params, engine),
            ).result

            val witness = assertIs<OpenTheoryResult.Sat>(result, "$engine: $result").assignment
            assertEquals(parseBigInt("4"), parseBigInt(witness.intValue(0)) + parseBigInt(witness.intValue(1)))
            assertTrue(result.stats.ls.completionsRefuted.sum > 0)
            assertTrue(!source.intBounds.hasLower(0) && !source.intBounds.hasUpper(0))
        }
    }

    @Test
    fun `wide integer objectives should keep exact values across strategy families`() {
        val value = parseBigInt("9223372036854775808")
        val source = Problem(
            0,
            intBounds = openBounds(),
            factors = arrayOf(Linear(intArrayOf(0), arrayOf(BIG_ONE), LinearOp.EQ, value)),
        )
        val request = OpenTheoryRequest(source, LinearObjective(intCoefficients = longArrayOf(1)))
        val params = TheoryParams(openWorkLimit = 1000, maxFlips = 4, alnsIterations = 1)

        val engines = listOf(FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED)
        for (engine in engines) {
            val result = assertIs<OpenTheoryExecution.Optimize>(
                OpenTheoryPipeline.execute(request, params, engine),
            ).result

            when (engine) {
                FiniteEngine.BACKTRACK, FiniteEngine.MIXED ->
                    assertEquals(value.toString(), assertIs<OpenTheoryOptimum.Optimal>(result).value.toString())

                else -> {
                    val bounded = assertIs<OpenTheoryOptimum.Bounded>(result)
                    assertEquals(value.toString(), bounded.value.toString())
                    assertEquals(value.toString(), bounded.incumbent?.intValue(0))
                }
            }
        }
    }

    @Test
    fun `exhausted heuristic allowances should perform no completion`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val controls = listOf(
            TheoryParams(maxFlips = 0),
            TheoryParams(maxInstructions = 0),
            TheoryParams(openWorkLimit = 0),
        )

        for (params in controls) {
            for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)) {
                val result = assertIs<OpenTheoryExecution.Satisfy>(
                    OpenTheoryPipeline.execute(
                        OpenTheoryRequest(source),
                        params,
                        engine,
                    ),
                ).result

                assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result).reason)
                assertEquals(0.0, result.stats.ls.completions.sum)
            }
        }
    }
}
