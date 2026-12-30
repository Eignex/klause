package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.AllDifferentTuples
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class AllDifferentTuplesInvariantGenerationTest {
    @Test
    fun `fixed coordinates should exhaust the repair budget before the movable suffix`() {
        val rows = List(2) { IntArray(1024) + (it + 1) }
        val domains = arrayOf(IntDomain(0, 0), IntDomain(0, 1), IntDomain(0, 1))
        val problem = Problem(0, domains.size, domains, arrayOf(AllDifferentTuples(rows)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
        state.assignAndRecompute(0, 0, 0)
        val sink = MoveSink()
        var polls = 0

        val generated = state.probe.scoringUnder(ExecutionControl { ++polls >= 2 }) {
            state.factors[0].proposeRepairMoves(state, 0, sink)
        }

        assertNull(generated)
        assertTrue(sink.list.isEmpty())
        state.factors[0].proposeRepairMoves(state, 0, sink)
        assertEquals(-1L, state.netDelta(sink.list.single()))
    }

    @Test
    fun `rows without coordinates should still respect the repair budget`() {
        val rows = List(1024) { intArrayOf() }
        val problem = Problem(0, 0, emptyArray(), arrayOf(AllDifferentTuples(rows)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.recompute()
        val sink = MoveSink()
        var polls = 0

        val generated = state.probe.scoringUnder(ExecutionControl { ++polls >= 2 }) {
            state.factors[0].proposeRepairMoves(state, 0, sink)
        }

        assertNull(generated)
        state.factors[0].proposeRepairMoves(state, 0, sink)
        assertTrue(sink.list.isEmpty())
    }

    @Test
    fun `checking equal wide rows should respect the budget before proposing an aliased move`() {
        val rows = List(2) { row -> IntArray(1024) { row } }
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf(AllDifferentTuples(rows)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 0)
        val sink = MoveSink()
        var polls = 0

        val generated = state.probe.scoringUnder(ExecutionControl { ++polls >= 2 }) {
            state.factors[0].proposeRepairMoves(state, 0, sink)
        }

        assertNull(generated)
        assertTrue(sink.list.isEmpty())
        state.factors[0].proposeRepairMoves(state, 0, sink)
        val move = sink.list.first()
        assertEquals(-1L, state.netDelta(move))
        state.apply(move)
        assertEquals(0L, state.cost)
    }
}
