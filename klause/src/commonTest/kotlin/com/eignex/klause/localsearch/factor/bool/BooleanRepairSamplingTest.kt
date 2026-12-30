package com.eignex.klause.localsearch.factor.bool

import com.eignex.klause.factor.arithmetic.LINEAR_REPAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.model.PbOp
import com.eignex.klause.solution.Move
import com.eignex.util.numbers.parseBigInt
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BooleanRepairSamplingTest {

    @Test
    fun `small rows should offer every repairing flip in variable order`() {
        val literals = IntArray(3) { Lit.make(it, true) }
        val wide = parseBigInt("18446744073709551616")
        val rows = listOf(
            Clause(literals),
            Cardinality.exactlyOne(literals),
            PseudoBoolean(longArrayOf(2, 2, 2), literals, PbOp.GE, 2L),
            PseudoBoolean(Array(3) { wide }, literals, PbOp.GE, wide),
        )
        val state = LocalSearchState(LocalSearchModel.open(Problem(3, 0, emptyArray(), rows)), Random(0))
        state.recompute()

        val proposals = rows.indices.map { id ->
            val sink = MoveSink()
            state.factors[id].proposeRepairMoves(state, id, sink)
            sink.list
        }

        val expected = literals.indices.map { Move.BoolFlip(it) }
        assertEquals(rows.map { expected }, proposals)
    }

    @Test
    fun `successive bounded repairs should reach fresh variables across wide bodies`() {
        val size = 2 * LINEAR_REPAIR_SAMPLE_CAP
        val literals = IntArray(size) { Lit.make(it, true) }
        val weights = LongArray(size) { 2L }
        val wide = parseBigInt("18446744073709551616")
        val exact = Array(size) { wide }
        val rows = mapOf(
            "clause" to Clause(literals),
            "cardinality" to Cardinality.exactlyOne(literals),
            "weighted" to PseudoBoolean(weights, literals, PbOp.GE, 2L),
            "exact" to PseudoBoolean(exact, literals, PbOp.GE, wide),
            "reified" to ReifiedPseudoBoolean(size, weights, literals, PbOp.GE, 2L),
            "exact reified" to ReifiedPseudoBoolean(size, exact, literals, PbOp.GE, wide),
        )

        val failures = rows.filterValues { row ->
            val problem = Problem(size + 1, 0, emptyArray(), listOf(row))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            state.assignment.setBool(size, true)
            state.recompute()
            val picks = List(2) {
                val sink = MoveSink()
                state.factors[0].proposeRepairMoves(state, 0, sink)
                sink.list.filterIsInstance<Move.BoolFlip>().map { it.varId }.filter { it != size }
            }
            picks.any { it.size !in 1..LINEAR_REPAIR_SAMPLE_CAP } ||
                picks.last().none { it !in picks.first() } || picks.flatten().none { it >= LINEAR_REPAIR_SAMPLE_CAP }
        }

        assertTrue(failures.isEmpty(), failures.keys.toString())
    }

    @Test
    fun `reified repairs should keep the indicator available outside the body sample`() {
        val size = 2 * LINEAR_REPAIR_SAMPLE_CAP
        val literals = IntArray(size) { Lit.make(it, true) }
        val wide = parseBigInt("18446744073709551616")
        val rows = listOf(
            ReifiedPseudoBoolean(size, LongArray(size) { 2L }, literals, PbOp.GE, 2L),
            ReifiedPseudoBoolean(size, Array(size) { wide }, literals, PbOp.GE, wide),
        )
        val state = LocalSearchState(LocalSearchModel.open(Problem(size + 1, 0, emptyArray(), rows)), Random(0))
        state.assignment.setBool(size, true)
        state.recompute()

        val proposals = rows.indices.map { id ->
            val sink = MoveSink()
            state.factors[id].proposeRepairMoves(state, id, sink)
            sink.list
        }

        assertTrue(proposals.all { Move.BoolFlip(size) in it })
    }

    @Test
    fun `wide structured swaps should exchange opposite values from fresh candidate sets`() {
        val size = LINEAR_REPAIR_SAMPLE_CAP * 4
        val literals = IntArray(size) { Lit.make(it, true) }
        val rows = listOf(
            Cardinality(literals, size / 2, size / 2),
            PseudoBoolean(LongArray(size) { 2L }, literals, PbOp.EQ, size.toLong()),
        )
        val state = LocalSearchState(LocalSearchModel.open(Problem(size, 0, emptyArray(), rows)), Random(1))
        for (v in literals.indices step 2) state.assignment.setBool(v, true)
        state.recompute()

        for (id in rows.indices) {
            val picks = List(2) {
                val sink = MoveSink()
                state.factors[id].proposeStructuredMoves(state, id, sink)
                sink.list.filterIsInstance<Move.Compound>()
            }

            assertTrue(picks.first().isNotEmpty())
            assertTrue(picks.last().any { it !in picks.first() })
            assertTrue(picks.flatten().all { state.netDelta(it) == 0L })
        }
    }

    @Test
    fun `slack flips and swaps should share one bounded set of variables`() {
        val size = LINEAR_REPAIR_SAMPLE_CAP * 4
        val literals = IntArray(size) { Lit.make(it, true) }
        val row = PseudoBoolean(LongArray(size) { 2L }, literals, PbOp.LE, 2L * size)
        val state = LocalSearchState(LocalSearchModel.open(Problem(size, 0, emptyArray(), listOf(row))), Random(1))
        for (v in literals.indices step 2) state.assignment.setBool(v, true)
        state.recompute()
        val sink = MoveSink()

        state.factors[0].proposeStructuredMoves(state, 0, sink)

        val flips = sink.list.filterIsInstance<Move.BoolFlip>()
        val swaps = sink.list.filterIsInstance<Move.Compound>()
        assertTrue(flips.size in 1..LINEAR_REPAIR_SAMPLE_CAP)
        assertTrue(swaps.isNotEmpty())
        assertTrue(swaps.all { swap -> swap.parts.all { it in flips } })
    }
}
