package com.eignex.klause.localsearch.movesource

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OBJECTIVE_SEED_MAX_PROPOSALS
import com.eignex.klause.localsearch.foldSweep
import com.eignex.klause.localsearch.maintainedState
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class ObjectiveSeedTest {
    @Test
    fun `functional Boolean objective leaves should generate source moves under pins`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val sweep = foldSweep(problem, BoolFoldDefinition(1, intArrayOf(Lit.make(0, false)), true))
        val objective = assertNotNull(
            sweep.functionalObjective(
                intArrayOf(),
                longArrayOf(),
                0,
                true,
                intArrayOf(1),
                longArrayOf(3),
            ),
        )
        for (pinned in listOf(false, true)) {
            val assumptions = if (pinned) Assumptions(bools = mapOf(0 to false)) else Assumptions.None
            val state = sweep.maintainedState(problem, pins = assumptions)
            state.shaping.objective = objective
            val proposals = MoveSink(assumptions).also { it.setInvariants(state.invariants) }

            ObjectiveSeed().generate(state, proposals)

            assertEquals(if (pinned) emptyList() else listOf(Move.BoolFlip(0)), proposals.list)
        }
    }

    @Test
    fun `wide linear objective should cap proposals per pick and rotate across improving variables`() {
        val count = OBJECTIVE_SEED_MAX_PROPOSALS * 2 + 10
        val problem = Problem(count, 0, emptyArray(), emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        val weights = LongArray(count) { 1L }
        for (i in 0 until count) {
            state.assignment.setBool(i, i % 2 == 0)
        }
        state.shaping.objective = LinearObjective(boolWeights = weights)
        val seed = ObjectiveSeed()
        val seen = HashSet<Int>()
        repeat(3) {
            val sink = MoveSink()
            seed.generate(state, sink)
            assertTrue(sink.list.size <= OBJECTIVE_SEED_MAX_PROPOSALS)
            for (move in sink.list) {
                val flip = move as Move.BoolFlip
                assertTrue(flip.varId % 2 == 0, "expected only improving bool flips, got ${flip.varId}")
                seen.add(flip.varId)
            }
        }
        val expectedImproving = (0 until count).count { it % 2 == 0 }
        assertEquals(expectedImproving, seen.size)
    }
}
