package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.solution.Move
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AllDifferentTuplesInvariantTest {
    @Test
    fun `a single wide tuple should respect the scoring budget`() {
        val rows = listOf(IntArray(1024), IntArray(1024) { 1 })
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf(AllDifferentTuples(rows)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 1)
        var polls = 0

        val delta = state.probe.scoringUnder(ExecutionControl { ++polls > 1 }) {
            state.netDelta(Move.IntSet(0, 1))
        }

        assertNull(delta)
        assertEquals(1L, state.netDelta(Move.IntSet(0, 1)))
    }

    @Test
    fun `interrupting a shared variable probe should preserve earlier tuple counts`() {
        val size = 512
        val rows = List(size) { intArrayOf(0, it + 1) } + listOf(intArrayOf(size + 1, 1))
        val domains = Array(size + 2) { IntDomain(0, size.toLong()) }
        val problem = Problem(0, domains.size, domains, arrayOf(AllDifferentTuples(rows)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(*LongArray(size + 2) { if (it > size) 1L else it.toLong() })
        var polls = 0

        val delta = state.probe.scoringUnder(ExecutionControl { ++polls > 3 }) {
            state.netDelta(Move.IntSet(0, 1))
        }

        assertNull(delta)
        val move = Move.IntSet(size + 1, 0)
        assertEquals(1L, state.netDelta(move))
        state.apply(move)
        assertEquals(1L, state.cost)
    }

    @Test
    fun `moves should update every row and repeated coordinate exactly once`() {
        val rows = listOf(intArrayOf(0, 0), intArrayOf(1, 2), intArrayOf(2, 0), intArrayOf(1, 1))
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1) }, arrayOf(AllDifferentTuples(rows)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))

        for (bits in 0 until 8) {
            for (variable in 0 until 3) state.assignment.setInt(variable, ((bits shr variable) and 1).toLong())
            state.recompute()
            val expected = rows.size - rows.map { row -> row.map(state.assignment::intValue) }.distinct().size
            assertEquals(expected.toLong(), state.cost)
            for (variable in 0 until 3) {
                val value = 1 - state.assignment.intValue(variable)
                val move = Move.IntSet(variable, value)
                val after = rows.size - rows.map { row ->
                    row.map {
                        if (it == variable) value else state.assignment.intValue(it)
                    }
                }.distinct().size
                assertEquals((after - expected).toLong(), state.netDelta(move))
                assertEquals(expected.toLong(), state.cost)
                val old = state.assignment.intValue(variable)
                state.apply(move)
                assertEquals(after.toLong(), state.cost)
                state.apply(Move.IntSet(variable, old))
                assertEquals(expected.toLong(), state.cost)
            }
        }
    }

    @Test
    fun `compound exchanges should preserve tuple scores through rollback`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) },
            arrayOf(AllDifferentTuples(listOf(intArrayOf(0, 1), intArrayOf(2, 3)))))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        for (variable in 0 until 4) state.assignment.setInt(variable, (variable / 2).toLong())
        state.recompute()
        val move = Move.Compound(listOf(Move.IntSet(0, 1), Move.IntSet(1, 1), Move.IntSet(2, 0), Move.IntSet(3, 0)))

        assertEquals(0L, state.netDelta(move))
        assertEquals(0L, state.cost)
        state.apply(move)

        assertEquals(0L, state.cost)
    }

    @Test
    fun `repairs should propose in-domain moves away from duplicate tuples`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) },
            arrayOf(AllDifferentTuples(listOf(intArrayOf(0, 1), intArrayOf(2, 3)))))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        for (variable in 0 until 4) state.assignment.setInt(variable, 0)
        state.recompute()
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertTrue(sink.list.isNotEmpty())
        for (move in sink.list) assertEquals(-1L, state.netDelta(move))
    }
}
