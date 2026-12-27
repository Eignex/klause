package com.eignex.klause.factor.circuit

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move.IntSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class CircuitInvariantTest {

    private fun fourNodeProblem(): Problem {
        val factor = Circuit(succ = intArrayOf(0, 1, 2, 3))
        return intProblem(factor, IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3))
    }

    @Test
    fun `applying a move that breaks the cycle should raise the cost`() {
        val problem = fourNodeProblem()
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(1, 2, 3, 0)
        assertEquals(0, state.cost)
        state.apply(IntSet(0, 2))
        assertTrue(state.cost > 0)
    }

    private fun nNodeCircuit(n: Int): Problem = intProblem(
        Circuit(succ = IntArray(n) { it }),
        *Array(n) { IntDomain(0, (n - 1).toLong()) },
    )

    private fun seedTour(state: LocalSearchState, n: Int) {
        for (i in 0 until n) state.assignment.setInt(i, ((i + 1) % n).toLong())
        state.recompute()
    }

    @Test
    fun `every structured circuit move should preserve the Hamiltonian tour`() {
        val n = 8
        val circuit = nNodeCircuit(n).bake()
        val state = LocalSearchState(circuit, Random(1L))
        seedTour(state, n)
        assertEquals(0, state.cost)
        val sink = MoveSink()
        state.factors[0].proposeStructuredMoves(state, 0, sink)
        for (move in sink.list) {
            val check = LocalSearchState(circuit, Random(0))
            seedTour(check, n)
            check.apply(move)
            assertEquals(0, check.cost, "$move")
        }
    }

    private fun subcircuitWithExcluded(): Problem = intProblem(
        Circuit(succ = intArrayOf(0, 1, 2, 3, 4, 5), subcircuit = true),
        *Array(6) { IntDomain(0, 5) },
    )

    private fun seededSubcircuit(seed: Long): LocalSearchState {
        val state = LocalSearchState(subcircuitWithExcluded().bake(), Random(seed))
        for (i in 0 until 5) state.assignment.setInt(i, ((i + 1) % 5).toLong())
        state.assignment.setInt(5, 5)
        state.recompute()
        return state
    }

    @Test
    fun `every structured subcircuit move should preserve the active sub-tour`() {
        val state = seededSubcircuit(1L)
        assertEquals(0, state.cost)
        val sink = MoveSink()
        state.factors[0].proposeStructuredMoves(state, 0, sink)
        for (move in sink.list) {
            val check = seededSubcircuit(0)
            check.apply(move)
            assertEquals(0, check.cost, "$move")
        }
    }

    @Test
    fun `incremental circuit scoring should match full recompute on representative transitions`() {
        val n = 5
        val baked = intProblem(
            Circuit(succ = IntArray(n) { it }),
            *Array(n) { IntDomain(-1, n.toLong()) },
        ).bake()
        val state = LocalSearchState(baked, Random(0))
        val oracle = LocalSearchState(baked, Random(0))
        state.assignAndRecompute(1, 2, 3, 4, 0)
        val steps = listOf(1 to 0L, 4 to 2L, 1 to 2L, 4 to 0L, 0 to 0L, 0 to -1L, 2 to 5L, 2 to 3L, 0 to 1L)

        for ((index, move) in steps.withIndex()) {
            val (v, target) = move
            val before = state.cost
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, target)
            state.apply(IntSet(v, target))
            for (i in 0 until n) oracle.assignment.setInt(i, state.assignment.intValue(i))
            oracle.recompute()
            assertEquals(oracle.cost, state.cost, "step=$index cost mismatch")
            assertEquals(oracle.cost - before, predicted.toLong(), "step=$index delta mismatch")
        }
    }

    @Test
    fun `incremental subcircuit scoring should match full recompute on representative transitions`() {
        val n = 5
        val baked = intProblem(
            Circuit(succ = IntArray(n) { it }, subcircuit = true),
            *Array(n) { IntDomain(-1, n.toLong()) },
        ).bake()
        val state = LocalSearchState(baked, Random(0))
        val oracle = LocalSearchState(baked, Random(0))
        state.assignAndRecompute(1, 2, 0, 3, 4)
        val steps = listOf(2 to 3L, 3 to 0L, 4 to 0L, 3 to 3L, 4 to 5L, 4 to 4L, 2 to 2L, 1 to 1L, 0 to 0L)

        for ((index, move) in steps.withIndex()) {
            val (v, target) = move
            val before = state.cost
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, target)
            state.apply(IntSet(v, target))
            for (i in 0 until n) oracle.assignment.setInt(i, state.assignment.intValue(i))
            oracle.recompute()
            assertEquals(oracle.cost, state.cost, "step=$index cost mismatch")
            assertEquals(oracle.cost - before, predicted.toLong(), "step=$index delta mismatch")
        }
    }

    @Test
    fun `incremental circuit scoring should match full recompute when variables are aliased`() {
        val baked = intProblem(
            Circuit(succ = intArrayOf(0, 1, 0, 2)),
            IntDomain(0, 3),
            IntDomain(0, 3),
            IntDomain(0, 3),
        ).bake()
        val state = LocalSearchState(baked, Random(0))
        val oracle = LocalSearchState(baked, Random(0))
        state.assignAndRecompute(1, 2, 0)

        for ((index, move) in listOf(0 to 3L, 2 to 1L, 0 to 1L).withIndex()) {
            val (v, target) = move
            val before = state.cost
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, target)
            state.apply(IntSet(v, target))
            for (i in 0 until 3) oracle.assignment.setInt(i, state.assignment.intValue(i))
            oracle.recompute()
            assertEquals(oracle.cost, state.cost, "step=$index cost mismatch")
            assertEquals(oracle.cost - before, predicted.toLong(), "step=$index delta mismatch")
        }
    }

    @Test
    fun `circuit seedFeasible should find a valid tour when canonical 0 to n cycle is forbidden`() {
        val n = 5
        // Forbid i -> (i + 1) % n for every node; i -> (i + 2) % n forms a valid 5-cycle.
        val domains = Array(n) { i ->
            val forbidden = ((i + 1) % n).toLong()
            IntDomain(0, (n - 1).toLong()).excludeValue(i.toLong()).excludeValue(forbidden)
        }
        val problem = intProblem(Circuit(succ = IntArray(n) { it }), *domains).bake()
        val state = LocalSearchState(problem, Random(7))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        state.recompute()
        assertEquals(0L, state.cost)
    }
}
