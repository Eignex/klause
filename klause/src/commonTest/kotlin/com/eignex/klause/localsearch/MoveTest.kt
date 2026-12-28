package com.eignex.klause.localsearch

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.*
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertFails
import kotlin.test.assertTrue

class MoveTest {

    private fun setupAllDifferentConflict(): Pair<Problem, LocalSearchState> {
        val factor = AllDifferent(intArrayOf(0, 1, 2))
        val problem = intProblem(factor, IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(5, 5, 0)
        return problem to state
    }

    @Test
    fun `compound should reject a nested compound and a single part`() {
        assertFails { Move.Compound(emptyList()) }
        assertFails { Move.Compound(listOf(Move.BoolFlip(0))) }
        assertFails {
            Move.Compound(
                listOf(
                    Move.BoolFlip(0),
                    Move.Compound(listOf(Move.BoolFlip(1), Move.BoolFlip(2))),
                ),
            )
        }
    }

    @Test
    fun `compound should be taboo if any part is taboo`() {
        val (_, state) = setupAllDifferentConflict()
        state.apply(Move.IntSet(0, 9))
        val compound = Move.Compound(listOf(Move.IntSet(0, 1), Move.IntSet(2, 7)))
        assertTrue(state.tabu.isTaboo(compound, tenure = 10), "x0 was just touched; compound must be tabu")

        val safe = Move.Compound(listOf(Move.IntSet(1, 4), Move.IntSet(2, 7)))
        assertTrue(!state.tabu.isTaboo(safe, tenure = 10), "x1/x2 untouched; compound must not be tabu")
    }
}
