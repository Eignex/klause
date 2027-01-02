package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.realProblem
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.columnAtom
import com.eignex.klause.solver.pipeline.polynomial.integerBesideReal
import com.eignex.klause.solver.pipeline.polynomial.minimize
import com.eignex.klause.solver.pipeline.polynomial.realVariable
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.theory.PolynomialStrategyParams
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.util.numbers.parseBigInt
import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class QuadraticObjectiveProgressTest(
    private val engine: FiniteEngine,
    private val sense: ObjectiveSense,
    private val openInteger: Boolean,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0} {1} openInteger={2}")
        fun variants(): List<Array<Any>> = listOf(FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH).flatMap { engine ->
            ObjectiveSense.entries.flatMap { sense ->
                listOf(false, true).map { arrayOf<Any>(engine, sense, it) }
            }
        }

        @JvmStatic
        @BeforeClass
        fun initializeSolver() {
            OpenTheoryPipeline.minimize(
                rootOfTwo().pipelineRequest(), rootObjective(), engine = FiniteEngine.BACKTRACK,
            )
        }

        private fun rootOfTwo() = realProblem(
            Product.real(0, 0, 1), realLower = doubleArrayOf(1.0, 2.0), realUpper = doubleArrayOf(2.0, 2.0),
        )

        private fun rootObjective() =
            QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(SemanticRational.ONE, realVariable())))
    }

    @Test
    fun `quadratic progress should publish the nearest objective in source direction`() {
        val x = PolynomialExpression.Variable(SourceRealId(1))
        val formula = PolynomialRealFormula.And(listOf(
            columnAtom(0, PolynomialRelation.EQ, parseBigInt("0")),
            PolynomialRealFormula.Atom(
                PolynomialExpression.Power(x, 2), PolynomialRelation.EQ,
                PolynomialExpression.Constant.of(parseBigInt("2")),
            ),
            columnAtom(1, PolynomialRelation.GT, parseBigInt("0")),
        ))
        val objective = rootObjective()
        val events = mutableListOf<Double>()
        val listener: (SearchEvent) -> Unit = { if (it is SearchEvent.Incumbent) events += it.objective }
        val params = PolynomialTheoryParams(strategy = PolynomialStrategyParams(
            backtrack = BacktrackParams(randomSeed = 0L, onEvent = listener),
            localSearch = LocalSearchParams(maxFlips = 1, randomSeed = 17, onEvent = listener),
        ))

        val execution = if (openInteger) {
            OpenTheoryPipeline.minimize(
                integerBesideReal(formula).pipelineRequest(),
                objective, NonlinearIntegerTheoryParams(polynomial = params, maximumMoves = 1), engine, sense,
            )
        } else {
            OpenTheoryPipeline.minimize(rootOfTwo().pipelineRequest(), objective, params, engine, sense)
        }

        val result = assertIs<QuadraticOptimizationResult.WithIncumbent>(execution.result)
        assertTrue(events.isNotEmpty())
        assertTrue(events.all { it == sqrt(2.0) }, events.toString())
        assertEquals(sqrt(2.0), result.stats.ls.incumbentObjective)
    }
}
