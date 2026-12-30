package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class TabuFilterTest {

    private fun smallState(): LocalSearchState {
        val factor = Cardinality.atLeastOne(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        for (i in 0 until problem.numFactors) state.factors[i].initialize(state, i)
        // Touch var 0 so isTaboo(BoolFlip(0), >=1) becomes true.
        state.apply(Move.BoolFlip(0))
        return state
    }

    private fun TabuFilter.admitted(state: LocalSearchState, moves: List<Move>): List<Move> {
        val sink = MoveSink()
        for (move in moves) {
            if (move is Move.Compound) sink.addCompound(move.parts)
            else sink.addPrimitive(MoveSink.keyOf(move), MoveSink.operandOf(move))
        }
        val output = IntArrayList()
        filterSink(state, sink, IntArrayList().apply { for (i in moves.indices) add(i) }, output)
        return List(output.size) { sink.moveAt(output[it]) }
    }

    @Test
    fun `a tabu second part should exclude the whole compound when another move is available`() {
        val state = smallState()
        val allowed = Move.BoolFlip(1)
        val compound = Move.Compound(listOf(allowed, Move.BoolFlip(0)))

        val out = TabuFilter(tenure = 1).admitted(state, listOf(allowed, compound))

        assertEquals(listOf<Move>(allowed), out)
    }

    @Test
    fun `filter should fall back to the full set when every move is tabu`() {
        val state = smallState()
        val filter = TabuFilter(tenure = 10)
        val moves = listOf<Move>(Move.BoolFlip(0))
        val out = filter.admitted(state, moves)
        assertEquals(moves, out)
    }

    @Test
    fun `aspiration should admit a tabu move that strictly improves cost`() {
        val factor = Cardinality.atLeastOne(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        for (i in 0 until problem.numFactors) state.factors[i].initialize(state, i)
        // Touch var 0 twice so it is tabu while flipping it strictly improves cost.
        state.apply(Move.BoolFlip(0))
        state.apply(Move.BoolFlip(0))

        val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
        val moves = listOf<Move>(Move.BoolFlip(0), Move.BoolFlip(1))
        val out = filter.admitted(state, moves)
        assertEquals(2, out.size, "OrImproving should admit the strictly-improving tabu move; got $out")
    }

    @Test
    fun `aspiration should admit a feasible objective improvement despite a recent write`() {
        val state = smallState()
        state.assignment.setBool(1, true)
        state.recompute()
        state.shaping.objective = LinearObjective(boolWeights = longArrayOf(1, 0))
        val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
        val moves = listOf<Move>(Move.BoolFlip(0), Move.BoolFlip(1))

        val out = filter.admitted(state, moves)

        assertEquals(moves, out)
    }

    @Test
    fun `objective aspiration should reject moves that break feasibility`() {
        val state = smallState()
        state.shaping.objective = LinearObjective(boolWeights = longArrayOf(1, 0))
        val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
        val moves = listOf<Move>(Move.BoolFlip(0), Move.BoolFlip(1))

        val out = filter.admitted(state, moves)

        assertEquals(listOf<Move>(Move.BoolFlip(1)), out)
    }

    @Test
    fun `objective aspiration should reject unchanged and worsening objectives`() {
        for (coefficient in longArrayOf(0, -1)) {
            val state = smallState()
            state.assignment.setBool(1, true)
            state.recompute()
            state.shaping.objective = LinearObjective(boolWeights = longArrayOf(coefficient, 0))
            val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
            val moves = listOf<Move>(Move.BoolFlip(0), Move.BoolFlip(1))

            val out = filter.admitted(state, moves)

            assertEquals(listOf<Move>(Move.BoolFlip(1)), out)
        }
    }

    @Test
    fun `objective aspiration should reject wide worsening integer changes`() {
        val half = 1L shl 62
        for ((coefficient, before, after) in listOf(
            Triple(1L, -half, half),
            Triple(Long.MAX_VALUE, 0L, 2L),
        )) {
            val problem = Problem(1, 1, arrayOf(IntDomain(before, after)), emptyArray())
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            state.assignAndRecompute(before)
            state.apply(Move.IntSet(0, after))
            state.apply(Move.IntSet(0, before))
            state.shaping.objective = LinearObjective(intCoefficients = longArrayOf(coefficient))
            val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
            val alternative = Move.BoolFlip(0)

            val out = filter.admitted(state, listOf(Move.IntSet(0, after), alternative))

            assertEquals(listOf<Move>(alternative), out)
        }
    }

    @Test
    fun `objective aspiration should retain unit improvements after wide compound cancellation`() {
        val half = 1L shl 62
        val problem = Problem(1, 2, arrayOf(IntDomain(0L, half), IntDomain(-half - 1L, 0L)), emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.recompute()
        state.apply(Move.IntSet(0, 1))
        state.apply(Move.IntSet(0, 0))
        state.shaping.objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
        val improving = Move.Compound(listOf(Move.IntSet(0, half), Move.IntSet(1, -half - 1)))
        val moves = listOf<Move>(Move.BoolFlip(0), improving)

        val out = filter.admitted(state, moves)

        assertEquals(moves, out)
        assertEquals(-1.0, state.objectiveDelta(checkNotNull(state.shaping.objective), improving))
    }

    @Test
    fun `objective aspiration should reject exact zero after wide compound cancellation`() {
        val half = 1L shl 53
        val state = LocalSearchState(LocalSearchModel.open(Problem(4, 0, emptyArray(), emptyArray())), Random(0))
        state.recompute()
        state.apply(Move.BoolFlip(0))
        state.apply(Move.BoolFlip(0))
        state.shaping.objective = LinearObjective(boolWeights = longArrayOf(half + 1, -half, -1, 0))
        val filter = TabuFilter(tenure = 10, aspiration = AspirationCriterion.OrImproving)
        val unchanged = Move.Compound(listOf(Move.BoolFlip(0), Move.BoolFlip(1), Move.BoolFlip(2)))
        val alternative = Move.BoolFlip(3)

        val out = filter.admitted(state, listOf(unchanged, alternative))

        assertEquals(listOf<Move>(alternative), out)
    }
}
