package com.eignex.klause.localsearch.movesource

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.FixedCadenceRestart
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.RealOperatorDefinitions
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.sqrt
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ContinuousPolishTest {

    @Test
    fun `polish should jointly close coupled quadratic and linear equalities`() {
        // x^2 = u, y^2 = v, u + v = 1, x - y = 0 => x = y = 1/sqrt(2)
        val source = realProblem(
            Power(Power.Coordinate.Real(SourceRealId(0)), 2, Power.Coordinate.Real(SourceRealId(2))),
            Power(Power.Coordinate.Real(SourceRealId(1)), 2, Power.Coordinate.Real(SourceRealId(3))),
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 1.0,
            ),
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0,
            ),
            realLower = doubleArrayOf(0.0, 0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(5.0, 5.0, 25.0, 25.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignment.setReal(0, 1.5)
        state.assignment.setReal(1, 0.3)
        state.assignment.setReal(2, 2.25)
        state.assignment.setReal(3, 0.09)
        state.recompute()
        assertTrue(state.cost > 0L)

        val sink = MoveSink()
        ContinuousPolish(cadence = 1).generate(state, sink)
        assertTrue(sink.list.isNotEmpty())
        state.apply(sink.list.single())

        assertEquals(0L, state.cost)
        val expected = 1.0 / sqrt(2.0)
        assertEquals(expected, state.assignment.realValue(0), 1e-6)
        assertEquals(expected, state.assignment.realValue(1), 1e-6)
    }

    @Test
    fun `polish should emit only searched coordinates when real operator DAG is active`() {
        // y = exp(x), x + y = 2
        val source = realProblem(
            RealFunction(RealFunction.Kind.EXP, 0, 1),
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 2.0,
            ),
            realLower = doubleArrayOf(-2.0, 0.0),
            realUpper = doubleArrayOf(2.0, 10.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        val ops = assertNotNull(RealOperatorDefinitions.detect(source, state.realDefinitions))
        state.realOperators = ops
        state.assignment.setReal(0, 1.5)
        ops.sweep(state)
        state.recompute()
        assertTrue(state.cost > 0L)

        val sink = MoveSink()
        ContinuousPolish(cadence = 1).generate(state, sink)
        val move = assertIs<Move.RealSet>(sink.list.single())
        assertEquals(0, move.varId)

        state.apply(move)
        assertEquals(0L, state.cost)
        val x = state.assignment.realValue(0)
        val y = state.assignment.realValue(1)
        assertEquals(exp(x), y, 1e-9)
        assertEquals(2.0, x + y, 1e-9)
    }

    @Test
    fun `polish should descend linear objective along active nonlinear equality manifold`() {
        // x + y = 2, u = x^2, v = y^2, z = u + v, minimize z (optimum at x = y = 1, z = 2)
        val source = realProblem(
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 2.0,
            ),
            Power(Power.Coordinate.Real(SourceRealId(0)), 2, Power.Coordinate.Real(SourceRealId(2))),
            Power(Power.Coordinate.Real(SourceRealId(1)), 2, Power.Coordinate.Real(SourceRealId(3))),
            Linear.real(
                intArrayOf(), doubleArrayOf(),
                intArrayOf(2, 3, 4), doubleArrayOf(1.0, 1.0, -1.0), LinearOp.EQ, 0.0,
            ),
            realLower = doubleArrayOf(0.0, 0.0, 0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(4.0, 4.0, 16.0, 16.0, 32.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, 0.0, 0.0, 1.0))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.shaping.objective = objective
        state.assignment.setReal(0, 2.0)
        state.assignment.setReal(1, 0.0)
        state.assignment.setReal(2, 4.0)
        state.assignment.setReal(3, 0.0)
        state.assignment.setReal(4, 4.0)
        state.recompute()
        assertEquals(0L, state.cost)

        val sink = MoveSink()
        ContinuousPolish(cadence = 1).generate(state, sink)
        assertTrue(sink.list.isNotEmpty())
        val move = sink.list.single()
        val eval = state.evaluateMove(move, objective)
        assertEquals(0L, eval.netDelta)
        assertTrue(eval.objectiveDelta < -0.5, "expected objective drop along x + y = 2, got ${eval.objectiveDelta}")

        state.apply(move)
        assertEquals(0L, state.cost)
        assertTrue(state.assignment.realValue(4) < 3.5)
    }

    @Test
    fun `cbls polish recipe should optimize coupled nonlinear equality model`() {
        // u = x^2, v = y^2, u + v = 2, minimize x + y => optimum x = y = -1, obj = -2
        val source = realProblem(
            Power(Power.Coordinate.Real(SourceRealId(0)), 2, Power.Coordinate.Real(SourceRealId(2))),
            Power(Power.Coordinate.Real(SourceRealId(1)), 2, Power.Coordinate.Real(SourceRealId(3))),
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 2.0,
            ),
            realLower = doubleArrayOf(-2.0, -2.0, 0.0, 0.0),
            realUpper = doubleArrayOf(2.0, 2.0, 4.0, 4.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 1.0, 0.0, 0.0))
        val recipe = LocalSearchCatalog.byLabel("cbls-polish/fixed")
        val completion = CandidateCompletion { sample, _ ->
            val x = sample.approximateRealValue(0)
            val y = sample.approximateRealValue(1)
            val u = sample.approximateRealValue(2)
            val v = sample.approximateRealValue(3)
            if (abs(x * x - u) < 1e-6 && abs(y * y - v) < 1e-6 && abs(u + v - 2.0) < 1e-6) {
                Completion.Witness(sample)
            } else {
                Completion.Refuted()
            }
        }
        val engine = LocalSearchEngine(
            LocalSearchModel.open(source),
            strategy = recipe.strategy,
            optimizeStrategy = recipe.optimizeStrategy,
            restartPolicy = recipe.strategy.schedule.restart ?: FixedCadenceRestart(),
            completion = completion,
        )
        val result = engine.improvements(
            objective,
            LocalSearchParams(maxFlips = 200, randomSeed = 1L),
            warm = null,
        ).last()
        val feasible = assertIs<MinimizeResult.WithSample>(result)
        val x = feasible.sample.approximateRealValue(0)
        val y = feasible.sample.approximateRealValue(1)
        assertTrue(abs(x * x + y * y - 2.0) < 1e-4, "expected circle feasibility, got ($x, $y)")
        assertTrue(x + y < -1.9, "expected objective near -2, got ${x + y}")
    }
}
