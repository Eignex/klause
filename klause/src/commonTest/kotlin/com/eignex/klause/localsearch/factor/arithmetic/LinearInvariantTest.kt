package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.LINEAR_PAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move.IntSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LinearInvariantTest {

    @Test
    fun `direct integer update should score the reverse move from the repaired row`() {
        val problem = intProblem(
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            IntDomain(0, 1), IntDomain(0, 1),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(1, 0)
        val row = state.factors[0]

        state.assignment.setInt(0, 0)
        row.applyIntSet(state, 0, 0, 1)

        assertEquals(0, row.violationDegree(state, 0))
        assertEquals(1, row.deltaIfIntSet(state, 0, 0, 1))
    }

    @Test
    fun `direct integer update should score the guard flip from the violated row`() {
        val guard = Lit.make(0, positive = true)
        val factor = Linear.implied(guard, longArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val problem = intProblem(arrayOf(IntDomain(0, 1)), factor, numBoolVars = 1)
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, bools = booleanArrayOf(true))
        val row = state.factors[0]

        state.assignment.setInt(0, 1)
        row.applyIntSet(state, 0, 0, 0)

        assertEquals(-1, row.deltaIfBoolFlipped(state, 0, 0))
    }

    @Test
    fun `wide equalities should sample repair pairs within the proposal budget`() {
        var visited = 0

        forEachLinearRepairPair(50_000, Random(0)) { a, b ->
            assertTrue(a != b)
            assertTrue(++visited <= LINEAR_PAIR_SAMPLE_CAP)
        }

        assertTrue(visited > 0)
    }

    @Test
    fun `inequality repairs should retain partial interior targets before full repairs`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE)) {
            for (coefficient in listOf(-1, 1)) {
                val decreasing = (op == LinearOp.LE) == (coefficient > 0)
                val initial = if (decreasing) 12L else 0L
                val partial = if (decreasing) 9L else 3L
                val full = if (decreasing) 3L else 9L
                val bound = coefficient * if (decreasing) 19 else 5
                val domain = assertNotNull(
                    IntDomain(0, 12).excludeValues(longArrayOf(1, 2, 4, 5, 6, 7, 8, 10, 11)),
                )
                val problem = intProblem(
                    Linear(intArrayOf(coefficient, coefficient), intArrayOf(0, 1), op, bound),
                    domain, domain,
                )
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
                state.assignAndRecompute(initial, initial)

                state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
                val moves = state.moveSink.list.toList()

                assertEquals(
                    listOf(IntSet(0, partial), IntSet(1, partial), IntSet(0, full), IntSet(1, full)),
                    moves,
                    "$op $coefficient",
                )
                for (move in moves) {
                    state.assignAndRecompute(initial, initial)
                    val before = state.cost
                    val predicted = state.netDelta(move)

                    state.apply(move)

                    assertTrue(predicted < 0L)
                    assertEquals(predicted, state.cost - before)
                    assertEquals((move as IntSet).newValue == full, state.cost == 0L)
                }
            }
        }
    }

    @Test
    fun `unreachable inequality bounds should retain partial endpoint repairs`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE)) {
            for (coefficient in listOf(-1, 1)) {
                val decreasing = (op == LinearOp.LE) == (coefficient > 0)
                val target = if (decreasing) 0L else 3L
                val bound = coefficient * if (decreasing) 5 else 15
                val problem = intProblem(
                    Linear(intArrayOf(coefficient, coefficient), intArrayOf(0, 1), op, bound),
                    IntDomain(0, 3), IntDomain(0, 10),
                )
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
                state.assignAndRecompute(3L - target, if (decreasing) 10L else 0L)
                val before = state.cost

                state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
                val move = state.moveSink.list.filterIsInstance<IntSet>().single { it.varId == 0 }
                val predicted = state.netDelta(move)
                state.apply(move)
                val committed = state.cost

                assertEquals(target, move.newValue, "$op $coefficient")
                assertTrue(predicted < 0L)
                assertTrue(committed > 0L)
                assertEquals(predicted, committed - before)
                state.recompute()
                assertEquals(committed, state.cost)
            }
        }
    }

    @Test
    fun `not-equal repair should step across a hole`() {
        val problem = intProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.NE, 6),
            IntDomain(0, 5).excludeValue(3), IntDomain(0, 5),
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(4, 2)
        assertTrue(state.factors[0].isViolated(state, 0))
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        val xTargets = sink.list.filterIsInstance<IntSet>().filter { it.varId == 0 }.map { it.newValue }
        assertEquals(setOf(2L, 5L), xTargets.toSet())
    }
}
