package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.freeBooleanProbeCandidates
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteBooleanProbeReplayTest {
    @Test
    fun `a completed probe should retain implications for the same baked root`() {
        val clause = Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause)).bake()
        val replay = FiniteBooleanProbeReplay()
        val token = ExecutionControl.Never
        assertTrue(Probing.probe(problem, 2, token, replay).isEmpty)

        val implications = ArrayList<Pair<Int, Int>>()
        assertNotNull(replay.take(problem, 2)).forEachImplication(token) { from, to -> implications.add(from to to) }

        assertEquals(
            listOf(Lit.make(0, true) to Lit.make(1, true), Lit.make(1, false) to Lit.make(0, false)),
            implications,
        )
    }

    @Test
    fun `rebuilding the root should discard the earlier implications`() {
        val clause = Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
        val source = Problem(2, 0, emptyArray(), listOf(clause))
        val replay = FiniteBooleanProbeReplay()
        assertTrue(Probing.probe(source.bake(), 2, ExecutionControl.Never, replay).isEmpty)

        val earlier = replay.take(source.withFactors(emptyArray()).bake(), 2)

        assertNull(earlier)
    }

    @Test
    fun `a dense implication sweep should leave no oversized replay`() {
        val size = 8
        val clauses = List(size) { v -> Clause(intArrayOf(Lit.make(v, false), Lit.make((v + 1) % size, true))) }
        val problem = Problem(size, 0, emptyArray(), clauses).bake()
        val replay = FiniteBooleanProbeReplay()

        assertTrue(Probing.probe(problem, size, ExecutionControl.Never, replay).isEmpty)

        assertNull(replay.take(problem, size))
    }

    @Test
    fun `a stop observed inside a hypothetical branch should discard the replay`() {
        val clause = Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause)).bake()
        val replay = FiniteBooleanProbeReplay()
        var selectionPolls = 0
        problem.freeBooleanProbeCandidates(2, ExecutionControl {
            selectionPolls++
            false
        })
        var polls = 0
        val token = ExecutionControl { ++polls == selectionPolls + 2 }

        assertTrue(Probing.probe(problem, 2, token, replay).isEmpty)

        assertNull(replay.take(problem, 2))
    }
}
