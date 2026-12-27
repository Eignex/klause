package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.movesource.ObjectiveSeed
import com.eignex.klause.localsearch.strategy.Cbls
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ImplicitSeedingTest {

    @Test
    fun `suspended implicit seeding should preserve pins and publish owners after every global`() {
        val problem = intProblem(
            Array(5) { IntDomain(0, 2) },
            AllDifferent(intArrayOf(0, 1)),
            AllDifferent(intArrayOf(0, 1, 2)),
            AllDifferent(intArrayOf(3, 4)),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(7), Assumptions(ints = mapOf(0 to 2L)))
        state.randomizeAssignment()
        val steps = state.seeding.seedSteps(state).iterator()
        while (steps.hasNext()) {
            assertNull(state.seeding.ownerInt)
            steps.next()
            if (state.seeding.ownerInt != null) break
        }
        state.recompute()

        assertEquals(2L, state.assignment.intValue(0))
        assertContentEquals(intArrayOf(-1, -1, 1, 2, 2), state.seeding.ownerInt)
        assertEquals(0L, state.cost)
        state.moveSink.addIntSet(2, state.assignment.intValue(0))
        assertTrue(state.moveSink.list.isEmpty())
        state.moveSink.addIntSet(1, state.assignment.intValue(0))
        assertTrue(state.moveSink.list.isNotEmpty())
    }

    @Test
    fun `only the owner should move an owned var`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2)),
            IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2),
        )
        val state = LocalSearchState(problem.bake(), Random(5))
        state.assignAndRecompute(0, 0, 0)
        state.seedImplicitFeasible()
        state.recompute()
        assertTrue(state.cost == 0L, "seeding leaves the all-different satisfied")

        // A generic add (no proposing factor) on an owned var is filtered out of the neighbourhood.
        val generic = MoveSink()
        generic.setOwners(state.seeding.ownerInt)
        generic.addIntSet(0, 2)
        assertTrue(generic.list.isEmpty())

        // The owner's own structure-preserving moves on the same vars survive the filter.
        val owned = MoveSink()
        owned.setOwners(state.seeding.ownerInt)
        owned.proposer = 0
        state.factors[0].proposeStructuredMoves(state, 0, owned)
        assertTrue(owned.list.isNotEmpty())
    }

    @Test
    fun `implicit seeding should permit side constraint repair and objective moves on shared variables`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 3) },
            AllDifferent(intArrayOf(0, 1, 2)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
        )
        val baked = problem.bake()
        val state = LocalSearchState(baked, Random(5))
        state.seedImplicitFeasible()
        state.recompute()

        assertContentEquals(intArrayOf(-1, 0, 0), state.seeding.ownerInt)
        state.assignment.setInt(0, 3L)
        state.shaping.objective = LinearObjective(intCoefficients = longArrayOf(1L, 0L, 0L))
        state.moveSink.clear()
        ObjectiveSeed().generate(state, state.moveSink)
        assertTrue(state.moveSink.list.isNotEmpty())

        val result = LocalSearchSolver(baked, strategy = Cbls(), seedImplicitOnRestart = true)
            .solve(LocalSearchParams(maxFlips = 200L, randomSeed = 1L))
        val sat = assertIs<SolveResult.Sat>(result)
        assertTrue(sat.assignment.intValue(0) >= 2L)
        assertEquals(3, (0..2).map { sat.assignment.intValue(it) }.toSet().size)
    }
}
