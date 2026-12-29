package com.eignex.klause.factor.bool

import com.eignex.klause.factor.arithmetic.LINEAR_REPAIR_SAMPLE_CAP
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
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
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class BooleanRepairSamplingTest {

    @Test
    fun `Boolean repairs should enumerate small bodies and resample wide ones while retaining indicators`() {
        val wide = parseBigInt("18446744073709551616")
        for (size in listOf(3, 2 * LINEAR_REPAIR_SAMPLE_CAP)) {
            val literals = IntArray(size) { Lit.make(it, true) }
            val weights = LongArray(size) { 2L }
            val exact = Array(size) { wide }
            val rows = listOf(
                Clause(literals),
                Cardinality.exactlyOne(literals),
                PseudoBoolean(weights, literals, PbOp.GE, 2L),
                PseudoBoolean(exact, literals, PbOp.GE, wide),
                ReifiedPseudoBoolean(size, weights, literals, PbOp.GE, 2L),
                ReifiedPseudoBoolean(size, exact, literals, PbOp.GE, wide),
            )
            val model = LocalSearchModel.open(Problem(size + 1, 0, emptyArray(), rows))
            val state = LocalSearchState(model, Random(0))
            state.assignment.setBool(size, true)
            state.recompute()

            for ((id, row) in rows.withIndex()) {
                val picks = List(2) {
                    val sink = MoveSink()
                    state.factors[id].proposeRepairMoves(state, id, sink)
                    val flips = sink.list.filterIsInstance<Move.BoolFlip>().map { it.varId }
                    assertEquals(row is ReifiedPseudoBoolean, size in flips)
                    flips.filter { it != size }
                }

                if (size <= LINEAR_REPAIR_SAMPLE_CAP) {
                    assertEquals(literals.indices.toList(), picks.first())
                } else {
                    assertTrue(picks.all { it.size in 1..LINEAR_REPAIR_SAMPLE_CAP })
                    assertTrue(picks.flatten().any { it >= LINEAR_REPAIR_SAMPLE_CAP })
                    assertNotEquals(picks.first(), picks.last())
                }
            }
        }
    }

    @Test
    fun `wide structured swaps and slack flips should use the same seeded sample of literals`() {
        val size = LINEAR_REPAIR_SAMPLE_CAP * 4
        val literals = IntArray(size) { Lit.make(it, true) }
        val rows = listOf(
            Cardinality(literals, 0, size),
            PseudoBoolean(LongArray(size) { 2L }, literals, PbOp.LE, 2L * size),
        )
        val model = LocalSearchModel.open(Problem(size, 0, emptyArray(), rows))
        for ((id, row) in rows.withIndex()) {
            val state = LocalSearchState(model, Random(1))
            for (v in literals.indices step 2) state.assignment.setBool(v, true)
            state.recompute()
            val sink = MoveSink()

            state.factors[id].proposeStructuredMoves(state, id, sink)

            val rng = Random(1)
            val sample = List(LINEAR_REPAIR_SAMPLE_CAP) { Move.BoolFlip(rng.nextInt(size)) }
            val swaps = sink.list.filterIsInstance<Move.Compound>()
            assertTrue(swaps.isNotEmpty())
            assertTrue(swaps.all { swap -> swap.parts.all { it in sample } })
            if (row is PseudoBoolean) assertEquals(sample, sink.list.filterIsInstance<Move.BoolFlip>())
        }
    }
}
