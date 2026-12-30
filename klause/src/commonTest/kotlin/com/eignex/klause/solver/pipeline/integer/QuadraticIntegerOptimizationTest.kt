package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.QuadraticPortfolioSearch
import com.eignex.klause.solver.pipeline.polynomial.columnAtom
import com.eignex.klause.solver.pipeline.polynomial.heuristicStrategy
import com.eignex.klause.solver.pipeline.polynomial.integerBesideReal
import com.eignex.klause.solver.pipeline.polynomial.integerProblem
import com.eignex.klause.solver.pipeline.polynomial.integerVariable
import com.eignex.klause.solver.pipeline.polynomial.realVariable
import com.eignex.klause.solver.pipeline.polynomial.squares
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class QuadraticIntegerOptimizationTest {
    @Test
    fun `an open integer quadratic should stop against its root relaxation within the declared gap`() {
        val source = NonlinearIntegerProblem(PolynomialRealFormula.Constant(true), 1, 0,
            mapOf("i" to 0), emptyMap(), emptyMap(), semantics = SourceSemantics(SourceFormat.IR,
                feasibilityTolerance = SourceTolerance(SemanticRational.ONE),
                optimalityTolerance = OptimalityTolerance(SemanticRational.ONE)).resolve())

        val result = backtrack(source, squareMinusSelf()).result

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result)
        assertTrue(optimum.gapClosed)
        assertEquals(BigFraction.ZERO, optimum.incumbent.value.rational)
        assertEquals(BigFraction.ofLong(-4).reciprocal(), optimum.bound.value.rational)
    }

    @Test
    fun `open wide integer optimum should preserve interleaved source identities`() {
        val source = integerBesideReal(PolynomialRealFormula.Constant(true), integerColumn = 1)
        val value = parseBigInt("100000000000000000000")
        val i = integerVariable()
        val x = realVariable()
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ONE, i, i),
                QuadraticObjectiveTerm(SemanticRational.of(parseBigInt("-200000000000000000000")), i),
                QuadraticObjectiveTerm(SemanticRational.ONE, x, x),
            ),
            SemanticRational.of(parseBigInt("10000000000000000000000000000000000000000")),
        )

        val execution = backtrack(source, objective)

        val result = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(value, result.incumbent.sample.exactIntValue(0))
        assertEquals(BigFraction.ZERO, result.incumbent.sample.algebraicReals?.single()?.rational)
        assertEquals(BigFraction.ZERO, result.incumbent.value.rational)
    }

    @Test
    fun `a sliced integer recession proof should retain the same checked point as uninterrupted search`() {
        val source = integerProblem(PolynomialRealFormula.Constant(true))
        val objective = squares(integerVariable(), weight = -1)
        val whole = assertIs<QuadraticOptimizationResult.Unbounded>(backtrack(source, objective).result)
        val params = NonlinearIntegerTheoryParams()
        val adapter = QuadraticIntegerOptimization(
            source, objective, params, FiniteEngine.BACKTRACK, ObjectiveSense.MINIMIZE,
            QuadraticNativeScope(params.polynomial), source.pipelineRequest().preparedPlan,
        )
        val handle = assertIs<QuadraticPortfolioSearch>(
            adapter.worker(ExecutionStrategy.COMPLETE).newResumableSearch { Double.POSITIVE_INFINITY },
        )

        val result = handle.use {
            var slices = 0
            while (!it.isDone && slices++ < 1024) it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 64) { }
            assertIs<QuadraticOptimizationResult.Unbounded>(it.completion)
        }

        assertEquals(whole.incumbent.sample.exactIntValue(0), result.incumbent.sample.exactIntValue(0))
    }

    @Test
    fun `recession projection should preserve coupled integer and real equality`() {
        val source = integerBesideReal(
            PolynomialRealFormula.Atom(
                PolynomialExpression.Variable(SourceRealId(0)),
                PolynomialRelation.EQ,
                PolynomialExpression.Variable(SourceRealId(1)),
            ),
            integerColumn = 1,
        )

        val execution = backtrack(source, squares(realVariable(), weight = -1))

        val result = assertIs<QuadraticOptimizationResult.Unbounded>(execution.result)
        val arithmetic = AlgebraicArithmetic()
        val integer = arithmetic.rational(BigFraction.ofInteger(result.incumbent.sample.exactIntValue(0)))
        assertEquals(0, arithmetic.compare(integer, requireNotNull(result.incumbent.sample.algebraicReals).single()))
    }

    @Test
    fun `integer maximization should preserve a nonzero source optimum and upper bound`() {
        val source = integerProblem(PolynomialRealFormula.Constant(true))
        val i = integerVariable()
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ofLong(-1), i, i),
                QuadraticObjectiveTerm(SemanticRational.ofLong(1), i),
            ),
            SemanticRational.ofLong(5),
        )

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(),
            objective,
            engine = FiniteEngine.BACKTRACK,
            sense = ObjectiveSense.MAXIMIZE,
        )

        val result = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ofLong(5), result.incumbent.value.rational)
        assertEquals(BigFraction.ofLong(5), result.bound.value.rational)
    }

    @Test
    fun `local real-coordinate repair should improve a mixed incumbent without proving unboundedness`() {
        val source = integerBesideReal(columnAtom(0, PolynomialRelation.EQ, parseBigInt("0")))
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(strategy = heuristicStrategy(maxFlips = 100000)),
            maximumMoves = 2,
        )

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), squares(realVariable(), weight = -1), params, FiniteEngine.LOCAL_SEARCH,
        )

        val result = assertIs<QuadraticOptimizationResult.BestFound>(execution.result)
        assertTrue(requireNotNull(result.incumbent.value.rational) <= BigFraction.ofLong(-4))
    }

    @Test
    fun `fractional real witnesses should not satisfy an integer square equation`() {
        val coordinate = PolynomialExpression.Variable(SourceRealId(0))
        val source = integerProblem(
            PolynomialRealFormula.And(
                listOf(
                    PolynomialRealFormula.Atom(
                        PolynomialExpression.Power(coordinate, 2),
                        PolynomialRelation.EQ,
                        PolynomialExpression.Constant.of(BIG_ONE, parseBigInt("4")),
                    ),
                    PolynomialRealFormula.Atom(
                        coordinate,
                        PolynomialRelation.GE,
                        PolynomialExpression.Constant.of(parseBigInt("0")),
                    ),
                ),
            ),
        )

        val execution = backtrack(source, squares(integerVariable()))

        assertIs<QuadraticOptimizationResult.Infeasible>(execution.result)
    }

    @Test
    fun `parallel integer traversal should preserve the exact fractional relaxation optimum`() {
        val source = integerProblem(PolynomialRealFormula.Constant(true))

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(),
            squareMinusSelf(),
            NonlinearIntegerTheoryParams(),
            FiniteEngine.MIXED,
            ObjectiveSense.MINIMIZE,
            4,
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ZERO, optimum.incumbent.value.rational)
        assertEquals(BigFraction.ZERO, optimum.bound.value.rational)
        assertTrue(optimum.stats.portfolio.arms.size >= 4)
    }

    @Test
    fun `the last permitted decision should retain its checked integer incumbent`() {
        val source = NonlinearIntegerProblem(
            PolynomialRealFormula.Not(PolynomialRealFormula.BooleanVariable(SourceBoolId(0))),
            1, 1, mapOf("i" to 0), emptyMap(), mapOf("p" to 0),
        )
        val objective = squares(integerVariable())
        val params = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(
            strategy = PolynomialStrategyParams(backtrack = BacktrackParams(
                randomSeed = 0L,
                nodeBudget = NodeBudget(1),
            )),
        ))

        val result = OpenTheoryPipeline.minimize(source.pipelineRequest(), objective, params, FiniteEngine.BACKTRACK)

        assertEquals(BigFraction.ZERO, assertIs<QuadraticOptimizationResult.WithIncumbent>(result.result)
            .incumbent.value.rational)
    }

    @Test
    fun `a deadline that also cancels the integer worker should be reported as the timeout`() {
        val clock = TestTimeSource()
        val deadline = ExecutionControl.until(clock.markNow() + 1.seconds)
        val params = integerParams(BacktrackParams(
            randomSeed = 0L, cancellation = deadline, onEvent = { clock += 2.seconds },
        ), timeout = deadline)

        val execution = OpenTheoryPipeline.minimize(
            integerProblem(PolynomialRealFormula.Constant(true)).pipelineRequest(), squareMinusSelf(), params,
            FiniteEngine.BACKTRACK,
        )

        assertEquals(TerminationReason.Timeout,
            assertIs<QuadraticOptimizationResult.BestFound>(execution.result).reason)
    }

    @Test
    fun `an exhausted work limit should be reported over a cancelled integer worker`() {
        val params = integerParams(
            BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { true }), maximumWork = 1L,
        )

        val execution = OpenTheoryPipeline.minimize(
            integerProblem(PolynomialRealFormula.Constant(true)).pipelineRequest(), squareMinusSelf(), params,
            FiniteEngine.BACKTRACK,
        )

        assertEquals(TerminationReason.BudgetExhausted,
            assertIs<QuadraticOptimizationResult.Unknown>(execution.result).reason)
    }

    @Test
    fun `sliced integer traversal should preserve exact completion and cumulative native work`() {
        val coordinate = PolynomialExpression.Variable(SourceRealId(0))
        val source = integerProblem(
            PolynomialRealFormula.Atom(
                PolynomialExpression.Power(coordinate, 2),
                PolynomialRelation.LE,
                PolynomialExpression.Constant.of(BigFraction.ofLong(4).num),
            ),
        )
        val objective = squareMinusSelf()
        val request = source.pipelineRequest()
        val params = NonlinearIntegerTheoryParams()
        val whole = OpenTheoryPipeline.minimize(request, objective, params, FiniteEngine.BACKTRACK)
        val native = QuadraticNativeScope(params.polynomial)
        val adapter = QuadraticIntegerOptimization(
            source,
            objective,
            params,
            FiniteEngine.BACKTRACK,
            ObjectiveSense.MINIMIZE,
            native,
            request.preparedPlan,
        )
        val handle = assertIs<QuadraticPortfolioSearch>(
            adapter.worker(ExecutionStrategy.COMPLETE).newResumableSearch { Double.POSITIVE_INFINITY },
        )
        var slices = 0

        while (!handle.isDone && slices++ < 1024) handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 64) { }
        val result = assertIs<QuadraticOptimizationResult.Optimal>(handle.completion)
        handle.close()
        adapter.close()

        assertTrue(slices > 1)
        assertEquals(BigFraction.ZERO, result.incumbent.value.rational)
        assertEquals(BigFraction.ZERO, result.bound.value.rational)
        assertEquals(whole.nativeWork, native.work)
        assertEquals(whole.result.stats.search.nodes.sum, result.stats.search.nodes.sum)
    }

    @Test
    fun `a neighborhood repair longer than its turn should end as it does in one turn`() {
        val whole = repairByTurns(instructions = Long.MAX_VALUE)
        val sliced = repairByTurns(instructions = 1)

        assertEquals(1, whole.turns)
        assertTrue(sliced.turns > 1)
        for (run in listOf(whole, sliced)) {
            assertEquals(BigFraction.ZERO,
                assertIs<QuadraticOptimizationResult.BestFound>(run.result).incumbent.value.rational)
        }
        assertEquals(whole.nativeWork, sliced.nativeWork)
    }

    @Test
    fun `a Boolean case without integer points should not keep the search from the other case`() {
        // Without p, y and w lie half a unit apart: real points at every size and no integer ones.
        val y = PolynomialExpression.Variable(SourceRealId(0))
        val w = PolynomialExpression.Variable(SourceRealId(1))
        val p = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val halfApart = PolynomialRealFormula.Atom(
            PolynomialExpression.Sum(listOf(
                y, PolynomialExpression.Product(listOf(PolynomialExpression.Constant.of(parseBigInt("-1")), w)),
            )),
            PolynomialRelation.EQ,
            PolynomialExpression.Constant.of(BIG_ONE, parseBigInt("2")),
        )
        val source = NonlinearIntegerProblem(
            PolynomialRealFormula.And(listOf(
                PolynomialRealFormula.Or(listOf(p, halfApart)),
                PolynomialRealFormula.Or(listOf(
                    PolynomialRealFormula.Not(p),
                    PolynomialRealFormula.And(listOf(
                        columnAtom(0, PolynomialRelation.GE, BIG_ONE), columnAtom(1, PolynomialRelation.GE, BIG_ONE),
                    )),
                )),
            )),
            2, 1, mapOf("y" to 0, "w" to 1), emptyMap(), mapOf("p" to 0),
        )
        val params = integerParams(BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(64)))

        val execution = OpenTheoryPipeline.minimize(
            source.pipelineRequest(), squares(integerVariable(0), integerVariable(1)), params, FiniteEngine.BACKTRACK,
        )

        val result = assertIs<QuadraticOptimizationResult.Optimal>(execution.result)
        assertEquals(BigFraction.ofLong(2), result.incumbent.value.rational)
    }

    private class RepairRun(val turns: Int, val result: QuadraticOptimizationResult?, val nativeWork: Long)

    // One neighborhood repair, run in turns of at most `instructions`.
    private fun repairByTurns(instructions: Long): RepairRun {
        val source = integerProblem(PolynomialRealFormula.Constant(true))
        val params = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(strategy = heuristicStrategy(Long.MAX_VALUE, alnsIterations = 1)),
        )
        val native = QuadraticNativeScope(params.polynomial)
        val adapter = QuadraticIntegerOptimization(
            source, squareMinusSelf(), params, FiniteEngine.ALNS, ObjectiveSense.MINIMIZE, native,
            source.pipelineRequest().preparedPlan,
        )
        val handle = adapter.worker(ExecutionStrategy.ALNS).newResumableSearch { Double.POSITIVE_INFINITY }
        var turns = 0
        assertIs<InstructionSlicedSearch>(handle).use {
            while (!it.isDone && turns < 1024) {
                turns++
                it.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, instructions = instructions)) { }
            }
        }
        return RepairRun(turns, assertIs<QuadraticPortfolioSearch>(handle).completion, native.work)
    }

    private fun squareMinusSelf() = QuadraticObjectiveSpec(
        squares(integerVariable()).terms + QuadraticObjectiveTerm(SemanticRational.ofLong(-1), integerVariable()),
    )

    private fun integerParams(
        backtrack: BacktrackParams, timeout: ExecutionControl = ExecutionControl.Never, maximumWork: Long? = null,
    ) = NonlinearIntegerTheoryParams(polynomial = PolynomialTheoryParams(
        maximumWork = maximumWork, timeout = timeout, strategy = PolynomialStrategyParams(backtrack = backtrack),
    ))

    private fun backtrack(source: NonlinearIntegerProblem, objective: QuadraticObjectiveSpec) =
        OpenTheoryPipeline.minimize(source.pipelineRequest(), objective, engine = FiniteEngine.BACKTRACK)
}
