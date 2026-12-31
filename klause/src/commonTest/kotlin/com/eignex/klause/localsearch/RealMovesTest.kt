package com.eignex.klause.localsearch

import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.relaxation.LpContinuousLocalSupport
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.search.ContinuousLocalSupport
import kotlin.math.abs
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class RealMovesTest {
    @Test
    fun `steps should reach both ends of a column's range and shrink between them`() {
        val state = at(problem(1, row(LinearOp.LE, 6.0, 2.0)), 1.0)

        val steps = proposed(state, support = intArrayOf(0), real = 0).map { reals(state, it)[0] }

        assertEquals(0.0, steps.min())
        assertEquals(3.0, steps.max())
        assertTrue(steps.any { it > 1.0 && it < 1.0 + 1e-6 } && steps.any { it < 1.0 && it > 1.0 - 1e-6 })
    }

    @Test
    fun `an equation should move with the columns it ties whichever one is picked`() {
        val state = at(problem(3, row(LinearOp.EQ, 1.0, 1.0, 1.0, 1.0)), 0.2, 0.3, 0.5)

        for (real in 0 until 3) {
            val points = proposed(state, intArrayOf(0, 1, 2), real).map { reals(state, it) }

            assertTrue(points.isNotEmpty())
            for (p in points) assertTrue(abs(p.sum() - 1.0) < 1e-12 && p.all { it >= 0.0 }, "${p.toList()}")
        }
    }

    @Test
    fun `an equation should tie its columns only while its activator holds`() {
        val tied = Linear.real(
            intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.EQ, 1.0,
            reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
        )
        val state = at(problem(2, tied, bools = 1), 0.2, 0.8)
        val moves = RealMoves(state, intArrayOf(0, 1))

        val free = proposed(state, moves, 0)
        state.apply(Move.BoolFlip(0))
        val bound = proposed(state, moves, 0)

        assertTrue(free.all { it is Move.RealSet })
        assertTrue(bound.isNotEmpty() && bound.all { it is Move.Compound })
    }

    @Test
    fun `computed reals should follow every step of the columns they read`() {
        val problem = problem(4, Product.real(0, 0, 1), Abs.real(2, 3), row(LinearOp.EQ, 5.0, 1.0, 0.0, 1.0, 0.0))
        val state = at(problem, 2.0, 4.0, 3.0, 3.0)

        val points = proposed(state, IntArray(4) { it }, 0).map { reals(state, it) }

        assertTrue(points.size > 1)
        for (p in points) {
            assertEquals(p[0] * p[0], p[1], 1e-12)
            assertEquals(5.0 - p[0], p[2], 1e-12)
            assertEquals(abs(p[2]), p[3])
        }
    }

    @Test
    fun `a blocked column should reach as far as all the unread columns together make way`() {
        val limited = arrayOf(row(LinearOp.LE, 0.0, 1.0, -1.0, -1.0))
        val upper = doubleArrayOf(10.0, 3.0, 3.0)
        val exact = Problem(
            0, 0, emptyArray(), limited, numRealVars = 3, realLower = DoubleArray(3), realUpper = upper,
        )

        for (problem in listOf(exact, tolerantReals(limited, DoubleArray(3), upper))) {
            val state = at(problem, 0.0, 0.0, 0.0, continuousSupport = LpContinuousLocalSupport)

            val reached = proposed(state, support = intArrayOf(0), real = 0).maxOf { reals(state, it)[0] }

            assertEquals(6.0, reached, 1e-9)
        }
    }

    @Test
    fun `a blocked column should fall back cleanly when no shift solver is attached`() {
        val limited = arrayOf(row(LinearOp.LE, 0.0, 1.0, -1.0, -1.0))
        val upper = doubleArrayOf(10.0, 3.0, 3.0)
        val problem = Problem(
            0, 0, emptyArray(), limited, numRealVars = 3, realLower = DoubleArray(3), realUpper = upper,
        )
        val state = at(problem, 0.0, 0.0, 0.0)

        val moves = proposed(state, support = intArrayOf(0), real = 0)

        assertTrue(moves.isNotEmpty())
        assertTrue(moves.all { reals(state, it)[0] <= 3.0 + 1e-9 })
    }

    @Test
    fun `a line through several columns should keep the rows that hold them`() {
        val state = at(problem(3, row(LinearOp.LE, 1.0, 1.0, 1.0, 1.0)), 0.3, 0.3, 0.4)
        val moves = RealMoves(state, intArrayOf(0, 1, 2))
        val sink = MoveSink()
        moves.beginPick()
        for (real in 0 until 3) moves.propose(sink, real)
        val single = sink.size

        moves.proposeTogether(sink)

        val together = sink.list.takeLast(sink.size - single).map { reals(state, it) }
        assertTrue(together.isNotEmpty())
        for (p in together) assertTrue(p.sum() <= 1.0 + 1e-9 && p.all { it in 0.0..10.0 }, "${p.toList()}")
    }

    private fun proposed(state: LocalSearchState, support: IntArray, real: Int): List<Move> =
        proposed(state, RealMoves(state, support), real)

    private fun proposed(state: LocalSearchState, moves: RealMoves, real: Int): List<Move> {
        val sink = MoveSink()
        moves.beginPick()
        moves.propose(sink, real)
        return sink.list
    }

    private fun reals(state: LocalSearchState, move: Move): DoubleArray {
        val point = DoubleArray(state.problem.numRealVars) { state.assignment.realValue(it) }
        for (part in if (move is Move.Compound) move.parts else listOf(move)) {
            if (part is Move.RealSet) point[part.varId] = part.newValue
        }
        return point
    }

    private fun at(
        problem: Problem,
        vararg reals: Double,
        continuousSupport: ContinuousLocalSupport? = null,
    ): LocalSearchState {
        val state = LocalSearchState(
            LocalSearchModel.open(problem), Random(1), LocalSearchTuning.DEFAULT, continuousSupport = continuousSupport,
        )
        for (r in reals.indices) state.assignment.setReal(r, reals[r])
        state.recompute()
        return state
    }

    private fun problem(count: Int, vararg factors: Factor, bools: Int = 0) = Problem(
        bools, 0, emptyArray(), arrayOf(*factors), numRealVars = count,
        realLower = DoubleArray(count), realUpper = DoubleArray(count) { 10.0 },
    )

    private fun row(op: LinearOp, bound: Double, vararg weights: Double): Factor =
        Linear.real(intArrayOf(), doubleArrayOf(), IntArray(weights.size) { it }, weights, op, bound)
}
