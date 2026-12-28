package com.eignex.klause.factor.table

import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.SteppedIntInvariant
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class MddInvariantTest {

    @Test
    fun `a path cost aliased to a repeated symbol should stay exact through stepped edits`() {
        val factor = Mdd(
            intArrayOf(0, 0), intArrayOf(1, 2, 1), intArrayOf(0, 8, 16),
            longArrayOf(0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0),
            0, intArrayOf(0), 4, 0,
        )
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setInt(0, 0)
        state.recompute()

        for (value in listOf(1L, 0L, 1L)) {
            val move = Move.IntSet(0, value)
            assertEquals(0L, state.netDelta(move))
            state.applySteps(move).forEach { }
            assertEquals(0L, state.cost)
            assertFalse(state.factors[0].isViolated(state, 0))
        }
    }

    @Test
    fun `weighted repeated coordinates should retain exact scores across compound edits and restoration`() {
        val records = ArrayList<Long>()
        val starts = IntArray(5)
        for (layer in 0 until 4) {
            starts[layer] = records.size
            for (from in 0 until if (layer == 0) 1 else 2) {
                for (symbol in 0..1) {
                    records.addAll(listOf(
                        from.toLong(), symbol.toLong(), (from xor symbol).toLong(), 2L + from + symbol,
                    ))
                }
            }
        }
        starts[4] = records.size
        val seq = intArrayOf(0, 1, 0, 2)
        val factor = Mdd(seq, intArrayOf(1, 2, 2, 2, 2), starts, records.toLongArray(), 0, intArrayOf(0), 4, 3)
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 20) }, arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        for (variable in 0..3) state.assignment.setInt(variable, 2)
        state.recompute()
        val words = (0 until 16).filter { it.countOneBits() % 2 == 0 }.map { mask ->
            val word = LongArray(4) { ((mask ushr it) and 1).toLong() }
            var parity = 0
            var weight = 0L
            for (symbol in word) {
                weight += 2 + parity + symbol
                parity = parity xor symbol.toInt()
            }
            word to weight
        }
        fun degree(): Long {
            val distance = words.minOf { (word, _) ->
                seq.indices.count { word[it] != state.assignment.intValue(seq[it]) }
            }
            val accepted = words.firstOrNull { (word, _) ->
                seq.indices.all { word[it] == state.assignment.intValue(seq[it]) }
            }
            val gap = if (accepted == null) 0L else kotlin.math.abs(state.assignment.intValue(3) - accepted.second)
            return distance + gap
        }

        val moves = listOf(
            Move.Compound(listOf(Move.IntSet(0, 0), Move.IntSet(1, 0), Move.IntSet(3, 10))),
            Move.Compound(listOf(Move.IntSet(2, 0), Move.IntSet(3, 10))),
            Move.Compound(listOf(Move.IntSet(0, 2), Move.IntSet(3, 15))),
        )
        val probes = listOf(0 to 1L, 1 to 2L, 2 to 0L, 3 to 8L)
        for (move in moves) {
            val before = state.assignment.snapshot()
            val cost = state.cost
            val predicted = state.netDelta(move)
            assertEquals(before, state.assignment.snapshot())
            assertEquals(cost, state.cost)
            for ((variable, value) in probes) {
                val delta = state.netDelta(Move.IntSet(variable, value))
                val old = state.assignment.intValue(variable)
                state.assignment.setInt(variable, value)
                assertEquals(degree() - cost, delta)
                state.assignment.setInt(variable, old)
            }
            state.apply(move)
            assertEquals(degree(), state.cost)
            assertEquals(state.cost - cost, predicted)
        }
    }

    @Test
    fun `cost-MDD seed should set the cost var to an edge weight beyond Int range`() {
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 4),
            transitions = longArrayOf(0, 1, 0, 3_000_000_000L),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = Problem(0, 2, arrayOf(IntDomain(1, 1), IntDomain(0, 5_000_000_000L)), arrayOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        assertTrue(state.factors[0].seedFeasible(state, 0))
        assertEquals(3_000_000_000L, state.assignment.intValue(1))
    }

    @Test
    fun `incremental degree and delta should match a full recompute over a stream of moves`() {
        val problem = intProblem(pairMdd(), IntDomain(1, 2), IntDomain(1, 2))
        val state = LocalSearchState(problem.bake(), Random(7))
        state.assignAndRecompute(1, 1)
        val rng = Random(99)
        repeat(4) { step ->
            val v = rng.nextInt(2)
            val nv = 1L + rng.nextInt(2)
            val before = state.factors[0].violationDegree(state, 0)
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, nv)
            state.apply(Move.IntSet(v, nv))
            val after = state.factors[0].violationDegree(state, 0)
            assertEquals(after - before, predicted, "step $step")
            val fresh = LocalSearchState(problem.bake(), Random(0))
            for (k in 0 until 2) fresh.assignment.setInt(k, state.assignment.intValue(k))
            fresh.recompute()
            assertEquals(
                fresh.factors[0].violationDegree(fresh, 0),
                state.factors[0].violationDegree(state, 0),
                "step $step",
            )
        }
    }

    @Test
    fun `a cost mdd word should be violated until its cost equals the path weight`() {
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 8),
            transitions = longArrayOf(0, 1, 0, 2, 0, 2, 0, 4),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = Problem(0, 2, arrayOf(IntDomain(1, 2), IntDomain(0, 5)), arrayOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(1, 4)
        val invariant = state.factors[0]

        val offBefore = invariant.isViolated(state, 0)
        val delta = invariant.deltaIfIntSet(state, 0, 1, 2L)

        assertTrue(offBefore)
        assertEquals(-invariant.violationDegree(state, 0), delta)
    }

    @Test
    fun `weighted mdd scoring should not depend on the order of matching transitions`() {
        val orders = listOf(
            longArrayOf(0, 7, 0, 0, 0, 7, 0, 2),
            longArrayOf(0, 7, 0, 2, 0, 7, 0, 0),
        )
        for (transitions in orders) {
            val factor = Mdd(
                seq = intArrayOf(0),
                numStatesPerLayer = intArrayOf(1, 1),
                layerStarts = intArrayOf(0, 8),
                transitions = transitions,
                initial = 0,
                accepting = intArrayOf(0),
                recordStride = 4,
                cost = 1,
            )
            val problem = Problem(0, 2, arrayOf(IntDomain(7, 7), IntDomain(0, 2)), arrayOf(factor))
            val state = LocalSearchState(problem.bake(), Random(0))
            state.assignAndRecompute(7, 2)
            val invariant = state.factors[0]

            assertFalse(invariant.isViolated(state, 0))
            assertEquals(0, invariant.violationDegree(state, 0))
            assertEquals(1, invariant.deltaIfIntSet(state, 0, 1, 1L))
            assertEquals(0, invariant.deltaIfIntSet(state, 0, 1, 0L))
            state.applySteps(Move.IntSet(0, 7L)).forEach { }
            assertEquals(0, invariant.violationDegree(state, 0))
        }
    }

    @Test
    fun `weighted mdd local scoring should retain cost violations outside signed Long distance`() {
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 4),
            transitions = longArrayOf(0, 7, 0, 1L),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = Problem(
            0,
            2,
            arrayOf(IntDomain(7, 7), IntDomain(Long.MIN_VALUE, 1L)),
            arrayOf(factor),
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(7, Long.MIN_VALUE)
        val invariant = state.factors[0]

        val degree = invariant.violationDegree(state, 0)
        val deltaToValid = invariant.deltaIfIntSet(state, 0, 1, 1L)
        val deltaOnNoOp = invariant.deltaIfIntSet(state, 0, 0, 7L)

        assertTrue(invariant.isViolated(state, 0))
        assertTrue(degree > 0)
        assertEquals(-degree, deltaToValid)
        assertEquals(0, deltaOnNoOp)
    }

    @Test
    fun `weighted mdd stepped initialization and cost moves should yield cooperatively on exponential prefix sets`() {
        val layers = 30
        val starts = IntArray(layers + 1) { it * 8 }
        val transitions = LongArray(layers * 8)
        for (i in 0 until layers) {
            val base = i * 8
            transitions[base] = 0L
            transitions[base + 1] = 0L
            transitions[base + 2] = 0L
            transitions[base + 3] = 0L
            transitions[base + 4] = 0L
            transitions[base + 5] = 0L
            transitions[base + 6] = 0L
            transitions[base + 7] = 1L shl i
        }
        val costVar = layers
        val factor = Mdd(
            seq = IntArray(layers) { it },
            numStatesPerLayer = IntArray(layers + 1) { 1 },
            layerStarts = starts,
            transitions = transitions,
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = costVar,
        )
        val domains = Array(layers + 1) { i ->
            if (i == costVar) IntDomain(0L, (1L shl layers) - 1L) else IntDomain(0L, 0L)
        }
        val problem = Problem(0, layers + 1, domains, arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        for (i in 0 until layers) state.assignment.setInt(i, 0L)
        state.assignment.setInt(costVar, 1L shl (layers - 1))
        val invariant = state.factors[0] as SteppedIntInvariant

        val initSteps = invariant.initializeSteps(state, 0).take(10).count()
        assertEquals(10, initSteps)

        state.assignment.setInt(costVar, 0L)
        state.recompute()
        assertEquals(0, invariant.violationDegree(state, 0))

        state.assignment.setInt(costVar, 1L shl (layers - 1))
        val moveSteps = invariant.applyIntSetSteps(state, 0, costVar, 0L).take(10).count()
        assertEquals(10, moveSteps)
    }

    @Test
    fun `stepped updates of a deep mdd with one state per layer should yield cooperatively`() {
        val layers = 2_000
        val factor = Mdd(
            seq = IntArray(layers) { it },
            numStatesPerLayer = IntArray(layers + 1) { 1 },
            layerStarts = IntArray(layers + 1) { it * 3 },
            transitions = LongArray(layers * 3),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 3,
        )
        val problem = Problem(0, layers, Array(layers) { IntDomain(0, 1) }, arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        val invariant = state.factors[0] as SteppedIntInvariant

        val steps = invariant.initializeSteps(state, 0).take(10).count()

        assertEquals(10, steps)
    }
}
