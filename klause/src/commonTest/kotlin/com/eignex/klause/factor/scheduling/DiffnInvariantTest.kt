package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DiffnInvariantTest {

    @Test
    fun `a cancelled position or size scan should leave the overlap available for retry`() {
        val n = 640
        val factor = Diffn(
            xs = IntArray(n) { it },
            ys = IntArray(n) { if (it == 0) n else n + 1 },
            widths = LongArray(n),
            heights = LongArray(n) { 1L },
            widthVars = IntArray(n) { if (it == 0) n + 2 else n + 3 },
            nonStrict = true,
        )
        val problem = Problem(0, n + 4, Array(n + 4) { IntDomain(0, n.toLong()) }, listOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        val values = LongArray(n + 4) {
            when (it) {
                in 2 until n -> it.toLong()
                n + 2, n + 3 -> 1L
                else -> 0L
            }
        }
        state.assignAndRecompute(*values)

        for (move in listOf(Move.IntSet(0, 1L), Move.IntSet(n, 1L), Move.IntSet(n + 2, 0L))) {
            var visits = 0L
            val control = ExecutionControl(Cancellation { visits >= n / 4 }, WorkMeter { visits += it })

            val delta = state.probe.scoringUnder(control) { state.netDelta(move) }

            assertNull(delta, "$move")
            assertEquals(1L, state.cost)
            assertEquals(1, state.factors[0].violationDegree(state, 0))
            assertEquals(-1L, state.netDelta(move))
        }
    }

    @Test
    fun `a shared coordinate recount should stop beyond collection and retry from the original count`() {
        val n = 128
        for (lastWidth in listOf(1L, 0L)) {
            val factor = Diffn(
                xs = IntArray(n) { if (it == 1) 0 else it },
                ys = IntArray(n) { n },
                widths = LongArray(n) { if (it == n - 1) lastWidth else 1L },
                heights = LongArray(n) { 1L },
            )
            val problem = Problem(0, n + 1, Array(n + 1) { IntDomain(0, n.toLong()) }, listOf(factor))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            state.assignAndRecompute(*LongArray(n + 1) { if (it == n) 0L else it.toLong() })
            val move = Move.IntSet(0, 2L)
            var visits = 0L
            val control = ExecutionControl(Cancellation { visits >= 4L * n }, WorkMeter { visits += it })

            val delta = state.probe.scoringUnder(control) { state.netDelta(move) }

            assertNull(delta, "lastWidth=$lastWidth")
            assertEquals(1L, state.cost)
            assertEquals(1, state.factors[0].violationDegree(state, 0))
            assertEquals(2L, state.netDelta(move))
            state.apply(move)
            assertEquals(3L, state.cost)
        }
    }

    // Probing and apply share the affected-pair formula, so only a full recount can catch a shared error.
    private fun assertDeltaMatchesRecompute(
        numIntVars: Int,
        domains: Array<IntDomain>,
        factor: Diffn,
        moves: List<Pair<Int, Long>>,
    ) {
        val problem = Problem(0, numIntVars, domains, listOf(factor))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.recompute()
        for ((step, move) in moves.withIndex()) {
            val (v, nv) = move
            val before = state.factors[0].violationDegree(state, 0)
            val predicted = state.factors[0].deltaIfIntSet(state, 0, v, nv)
            state.apply(Move.IntSet(v, nv))
            val applied = state.factors[0].violationDegree(state, 0)
            state.recompute()
            val after = state.factors[0].violationDegree(state, 0)
            assertEquals(after, applied, "step $step: set v=$v to $nv")
            assertEquals(after - before, predicted, "step $step: set v=$v to $nv")
        }
    }

    @Test
    fun `a sparse repair should stop on disjoint pairs and find the overlap on retry`() {
        val n = 640
        val factor = Diffn(IntArray(n) { it }, IntArray(n) { n }, LongArray(n) { 1L }, LongArray(n) { 1L })
        val domains = Array(n + 1) { if (it == n) IntDomain(0, 0) else IntDomain(0, 2L * n) }
        val problem = Problem(0, n + 1, domains, listOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        // Opposite indices keep the overlapping pair apart under any cyclic starting offset.
        state.assignAndRecompute(*LongArray(n + 1) { if (it == n / 2 || it == n) 0L else 2L * it })
        val sink = MoveSink()
        var visits = 0L
        state.inspectionWork = WorkMeter { visits += it }

        val chosen = state.scoringPick(ExecutionControl { visits >= n / 4 }) {
            state.factors[0].proposeRepairMoves(state, 0, sink)
            sink.list.firstOrNull()
        }

        assertNull(chosen)
        assertTrue(sink.list.isEmpty())
        assertEquals(1L, state.cost)
        state.factors[0].proposeRepairMoves(state, 0, sink)
        state.apply(sink.list.first())
        assertEquals(0L, state.cost)
    }

    @Test
    fun `deltaIfIntSet should match full recompute with constant sizes`() {
        assertDeltaMatchesRecompute(
            numIntVars = 8,
            domains = Array(8) { IntDomain(0, 4) },
            factor = Diffn(
                xs = intArrayOf(0, 1, 2, 3),
                ys = intArrayOf(4, 5, 6, 7),
                widths = longArrayOf(2, 1, 2, 1),
                heights = longArrayOf(1, 2, 2, 1),
            ),
            moves = listOf(1 to 2L, 6 to 2L, 3 to 3L, 4 to 1L, 1 to 1L, 6 to 1L),
        )
    }

    @Test
    fun `deltaIfIntSet should match full recompute with variable sizes`() {
        val domains = Array(16) { if (it < 8) IntDomain(0, 4) else IntDomain(1, 3) }
        assertDeltaMatchesRecompute(
            numIntVars = 16,
            domains = domains,
            factor = Diffn(
                xs = intArrayOf(0, 1, 2, 3),
                ys = intArrayOf(4, 5, 6, 7),
                widths = LongArray(4),
                heights = LongArray(4),
                widthVars = intArrayOf(8, 9, 10, 11),
                heightVars = intArrayOf(12, 13, 14, 15),
            ),
            moves = listOf(8 to 3L, 1 to 2L, 8 to 2L, 13 to 3L, 6 to 2L, 13 to 2L, 5 to 1L),
        )
    }

    @Test
    fun `2d bottom left fill seeding should pack rectangles inside a tight box`() {
        // Four 2x2 squares in a 4x4 box: a 1D x-strip needs width 8 and fails, 2D BLF packs all four at (0..2, 0..2).
        val factor = Diffn(
            xs = intArrayOf(0, 1, 2, 3),
            ys = intArrayOf(4, 5, 6, 7),
            widths = longArrayOf(2, 2, 2, 2),
            heights = longArrayOf(2, 2, 2, 2),
        )
        val problem = Problem(0, 8, Array(8) { IntDomain(0, 2) }, listOf(factor)).bake()
        val state = LocalSearchState(problem, Random(0))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        state.recompute()
        assertEquals(0L, state.cost)
    }

    @Test
    fun `structured diffn swaps should preserve feasibility for unequal sizes`() {
        val factor = Diffn(
            xs = intArrayOf(0, 1, 2),
            ys = intArrayOf(3, 4, 5),
            widths = longArrayOf(2, 1, 1),
            heights = longArrayOf(2, 1, 1),
        )
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 4) }, listOf(factor)).bake()
        val state = LocalSearchState(problem, Random(3))
        state.assignment.setInt(0, 0L)
        state.assignment.setInt(3, 0L)
        state.assignment.setInt(1, 3L)
        state.assignment.setInt(4, 0L)
        state.assignment.setInt(2, 0L)
        state.assignment.setInt(5, 3L)
        state.recompute()
        assertEquals(0L, state.cost)
        val sink = MoveSink()
        repeat(8) { state.factors[0].proposeStructuredMoves(state, 0, sink) }
        for (move in sink.list) {
            val check = LocalSearchState(problem, Random(0))
            for (v in 0 until 6) check.assignment.setInt(v, state.assignment.intValue(v))
            check.recompute()
            check.apply(move)
            assertEquals(0L, check.cost, "$move")
        }
    }

    @Test
    fun `overlap count above signed int max should remain violated with positive degree`() {
        val count = 65_537
        val xs = IntArray(count) { if (it == 0) 2 else 0 }
        val ys = IntArray(count) { if (it == 0) 3 else 1 }
        val factor = Diffn(xs, ys, LongArray(count) { 1L }, LongArray(count) { 1L })
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) }, listOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))

        state.assignAndRecompute(0L, 0L, 0L, 0L)
        val initialPairs = count.toLong() * (count - 1).toLong() / 2L
        val expectedInitial = compressViolation(initialPairs, state.violationSoftCap)
        val afterPairs = (count - 1).toLong() * (count - 2).toLong() / 2L
        val expectedAfter = compressViolation(afterPairs, state.violationSoftCap)

        assertTrue(state.factors[0].isViolated(state, 0))
        assertEquals(expectedInitial, state.factors[0].violationDegree(state, 0))
        assertEquals(expectedInitial.toLong(), state.cost)
        assertEquals(expectedAfter - expectedInitial, state.factors[0].deltaIfIntSet(state, 0, 2, 1L))

        state.apply(Move.IntSet(2, 1L))

        assertTrue(state.factors[0].isViolated(state, 0))
        assertEquals(expectedAfter, state.factors[0].violationDegree(state, 0))
        assertEquals(expectedAfter.toLong(), state.cost)
    }

    @Test
    fun `sweep overlap count should match pairwise count on touching and extreme rectangles`() {
        val domain = IntDomain(0, Long.MAX_VALUE)
        val factor = Diffn(
            xs = intArrayOf(0, 1, 2, 3, 4, 5),
            ys = intArrayOf(6, 7, 8, 9, 10, 11),
            widths = longArrayOf(2, 2, 2, 2, 1, 2),
            heights = longArrayOf(2, 2, 2, 2, 1, 2),
        )
        val problem = Problem(0, 12, Array(12) { domain }, listOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(
            0L, 2L, 0L, 1L, Long.MAX_VALUE, Long.MAX_VALUE,
            0L, 0L, 2L, 1L, Long.MAX_VALUE, Long.MAX_VALUE,
        )

        assertEquals(4, state.factors[0].violationDegree(state, 0))

        for (nonStrict in listOf(true, false)) {
            val zeroFactor = Diffn(
                xs = intArrayOf(0, 1),
                ys = intArrayOf(2, 3),
                widths = longArrayOf(4, 0),
                heights = longArrayOf(4, 1),
                nonStrict = nonStrict,
            )
            val zeroProblem = Problem(0, 4, Array(4) { IntDomain(0, 4) }, listOf(zeroFactor))
            val zeroState = LocalSearchState(LocalSearchModel.open(zeroProblem), Random(0))
            zeroState.assignAndRecompute(0L, 1L, 0L, 1L)

            assertEquals(if (nonStrict) 0 else 1, zeroState.factors[0].violationDegree(zeroState, 0))
        }
    }
}
