package com.eignex.klause.factor.global

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.solution.Move.IntSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BinPackingInvariantTest {

    @Test
    fun `repair moves should target bins with spare capacity beyond bins zero and one`() {
        val factor = BinPacking(intArrayOf(0, 1, 2, 3, 4), longArrayOf(4L, 4L, 4L, 4L, 4L), capacity = 6L)
        val problem = intProblem(factor, *Array(5) { IntDomain(0, 4) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 0, 1, 1, 2)
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        val moves = sink.list.filterIsInstance<IntSet>()
        assertTrue(moves.isNotEmpty())
        for (move in moves) {
            assertTrue(move.varId in 0..3, "expected overloaded item, got $move")
            assertTrue(move.newValue in 3L..4L, "expected spare bin 3 or 4, got $move")
            assertTrue(state.netDelta(move) < 0L, "expected improving move, got $move")
        }
    }

    @Test
    fun `repair moves should offer tightest fitting nonempty bin when available`() {
        val factor = BinPacking(intArrayOf(0, 1, 2, 3), longArrayOf(2L, 6L, 6L, 4L), capacity = 6L)
        val problem = intProblem(factor, *Array(4) { IntDomain(0, 4) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 0, 1, 2)
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        val itemZeroTargets = sink.list.filterIsInstance<IntSet>().filter { it.varId == 0 }.map { it.newValue }.toSet()
        assertTrue(2L in itemZeroTargets, "expected best-fit nonempty bin 2 in $itemZeroTargets")
        assertTrue(state.netDelta(IntSet(0, 2L)) < 0L)
    }

    @Test
    fun `repair moves should reach bins beyond zero and one when all bins are full`() {
        val factor = BinPacking(IntArray(9) { it }, LongArray(9) { 5L }, capacity = 5L)
        val problem = intProblem(factor, *Array(9) { IntDomain(0, 5) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 0, 0, 0, 1, 2, 3, 4, 5)
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        val proposedTargets = sink.list.filterIsInstance<IntSet>().map { it.newValue }.toSet()
        assertTrue(proposedTargets.any { it >= 2L }, "expected targets >= 2, got $proposedTargets")
    }

    @Test
    fun `wide bin domains should propose feasible repairs without walking the interval`() {
        val factor = BinPacking(intArrayOf(0, 1, 2), longArrayOf(4L, 4L, 4L), capacity = 6L)
        val problem = intProblem(factor, *Array(3) { IntDomain(0, 1_000_000_000L) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0, 0, 1)
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertTrue(sink.list.isNotEmpty())
        for (move in sink.list) assertTrue(state.netDelta(move) < 0L, "expected improving move, got $move")
    }

    @Test
    fun `moving items through distinct bins should release emptied load slots`() {
        val factor = BinPacking(intArrayOf(0, 1), longArrayOf(1L, 3L), capacity = 3L)
        val problem = intProblem(factor, IntDomain(0L, 1_000_000_000L), IntDomain(0L, 1_000_000_000L))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, 10_000L)

        for (bin in 1L..200L) {
            state.apply(IntSet(0, bin))
        }
        state.apply(IntSet(1, 20_000L))
        state.apply(IntSet(0, 20_000L))

        val payload = state.refPayload[0] as BinPackingState
        assertEquals(1, payload.slots.size)
        assertEquals(1, payload.loads.size)
        assertEquals(1, payload.slotBins.size)
        assertEquals(4L, payload.loadOf(20_000L))
        assertEquals(0L, payload.loadOf(0L))
        assertEquals(0L, payload.loadOf(10_000L))
        assertEquals(1L, payload.overage)
    }
}
