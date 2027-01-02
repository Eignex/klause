package com.eignex.klause.localsearch.movesource

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.RealOperatorDefinitions
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ContinuousManifoldDescentTest {

    @Test
    fun `manifold descent should slide along linear equality while lowering objective`() {
        // x + y = 4, 0 <= x, y <= 4, minimize x
        val source = realProblem(
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 4.0,
            ),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(4.0, 4.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0, 0.0))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.shaping.objective = objective
        state.assignment.setReal(0, 3.0)
        state.assignment.setReal(1, 1.0)
        state.recompute()
        assertEquals(0L, state.cost)

        val sink = MoveSink()
        ContinuousManifoldDescent().generate(state, sink)
        assertTrue(sink.list.isNotEmpty())
        val best = sink.list.minBy { state.evaluateMove(it, objective).objectiveDelta }
        val eval = state.evaluateMove(best, objective)
        assertEquals(0L, eval.netDelta)
        assertTrue(eval.objectiveDelta < -1.0, "expected feasible descent along x + y = 4, got ${eval.objectiveDelta}")
    }

    @Test
    fun `manifold descent should omit real operator outputs and let DAG sweep objective`() {
        // x + y = 4, z = x * y, minimize -z (optimum at x = y = 2, z = 4)
        val source = realProblem(
            Linear.real(
                intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 4.0,
            ),
            Product.real(0, 1, 2),
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(4.0, 4.0, 16.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, -1.0))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        val ops = assertNotNull(RealOperatorDefinitions.detect(source, state.realDefinitions))
        state.realOperators = ops
        state.shaping.objective = objective
        state.assignment.setReal(0, 0.5)
        state.assignment.setReal(1, 3.5)
        ops.sweep(state)
        state.recompute()
        assertEquals(0L, state.cost)

        val sink = MoveSink()
        ContinuousManifoldDescent().generate(state, sink)
        assertTrue(sink.list.isNotEmpty())
        assertTrue(sink.list.none { touchesReal(it, 2) })
        val best = sink.list.minBy { state.evaluateMove(it, objective).objectiveDelta }
        val eval = state.evaluateMove(best, objective)
        assertEquals(0L, eval.netDelta)
        assertTrue(eval.objectiveDelta < -1.0, "expected -x*y to decrease, got ${eval.objectiveDelta}")
    }

    private fun touchesReal(move: Move, realVar: Int): Boolean = when (move) {
        is Move.RealSet -> move.varId == realVar
        is Move.Compound -> move.parts.any { touchesReal(it, realVar) }
        else -> false
    }
}
