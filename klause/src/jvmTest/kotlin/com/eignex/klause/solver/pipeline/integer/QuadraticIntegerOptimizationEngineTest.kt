package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.columnAtom
import com.eignex.klause.solver.pipeline.polynomial.heuristicStrategy
import com.eignex.klause.solver.pipeline.polynomial.integerBesideReal
import com.eignex.klause.solver.pipeline.polynomial.integerProblem
import com.eignex.klause.solver.pipeline.polynomial.integerVariable
import com.eignex.klause.solver.pipeline.polynomial.realVariable
import com.eignex.klause.solver.pipeline.polynomial.squares
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class QuadraticIntegerOptimizationEngineTest(private val engine: FiniteEngine) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<Array<FiniteEngine>> = listOf(
            FiniteEngine.BACKTRACK,
            FiniteEngine.LOCAL_SEARCH,
            FiniteEngine.ALNS,
            FiniteEngine.MIXED,
        ).map { arrayOf(it) }
    }

    @Test
    fun `wide source equality should supply exact checked heuristic centers`() {
        val wide = parseBigInt("100000000000000000000")
        val source = integerProblem(columnAtom(0, PolynomialRelation.EQ, wide))
        val params = params(heuristicStrategy(maxFlips = 1000, alnsIterations = 2), maximumMoves = 1)

        val execution = minimize(source, squares(integerVariable()), params)

        val result = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result)
        assertEquals(wide, result.incumbent.sample.exactIntValue(0))
        assertEquals(
            BigFraction.of(parseBigInt("10000000000000000000000000000000000000000"), BIG_ONE),
            result.incumbent.value.rational,
        )
        if (engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.MIXED) {
            assertIs<QuadraticOptimizationResult.Optimal>(result)
        } else {
            assertIs<QuadraticOptimizationResult.BestFound>(result)
        }
        if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
            assertTrue(result.stats.ls.moves.sum > 0)
        }
        if (engine == FiniteEngine.MIXED) assertEquals(1, result.stats.portfolio.arms.size)
        assertEquals(execution.polynomialStats.workSpent + execution.numericalWork, execution.nativeWork)
    }

    @Test
    fun `integer assumption should survive every quadratic strategy`() {
        val source = integerProblem(PolynomialRealFormula.Constant(true))
        val strategy = heuristicStrategy(1000, alnsIterations = 2, assumptions = Assumptions.None.withInt(0, 2))

        val execution = minimize(source, squares(integerVariable()), params(strategy, maximumMoves = 2))

        val result = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result)
        assertEquals(parseBigInt("2"), result.incumbent.sample.exactIntValue(0))
        assertEquals(BigFraction.ofLong(4), result.incumbent.value.rational)
        if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
            assertIs<QuadraticOptimizationResult.BestFound>(result)
        }
    }

    @Test
    fun `strict continuous limit should stay unattained after integer completion`() {
        val source = integerBesideReal(
            PolynomialRealFormula.And(
                listOf(
                    columnAtom(0, PolynomialRelation.EQ, parseBigInt("1")),
                    columnAtom(1, PolynomialRelation.GT, parseBigInt("0")),
                ),
            ),
        )
        val params = params(heuristicStrategy(maxFlips = 1000, alnsIterations = 1), maximumMoves = 1)

        val execution = minimize(source, squares(integerVariable(), realVariable()), params)

        val result = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result)
        assertEquals(parseBigInt("1"), result.incumbent.sample.exactIntValue(0))
        assertTrue(requireNotNull(result.incumbent.value.rational) > BigFraction.ONE)
        if (engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.MIXED) {
            assertEquals(
                BigFraction.ONE,
                assertIs<QuadraticOptimizationResult.UnattainedLimit>(result).bound.value.rational,
            )
        } else {
            assertIs<QuadraticOptimizationResult.BestFound>(result)
        }
    }

    private fun params(strategy: PolynomialStrategyParams, maximumMoves: Long) = NonlinearIntegerTheoryParams(
        polynomial = PolynomialTheoryParams(strategy = strategy),
        maximumMoves = maximumMoves,
    )

    private fun minimize(
        source: NonlinearIntegerProblem,
        objective: QuadraticObjectiveSpec,
        params: NonlinearIntegerTheoryParams,
    ) = OpenTheoryPipeline.minimize(source.pipelineRequest(), objective, params, engine)
}
