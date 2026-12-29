package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class LocalSearchEnginePreparationTest {
    @Test
    fun `initial repair work should follow factor incidence even when each variable has many alternatives`() {
        val variables = IntArray(64) { it }
        val row = Linear(IntArray(variables.size) { 1 }, variables, LinearOp.GE, 1024)
        val work = listOf(1L, 15L).map { upper ->
            val problem = intProblem(Array(variables.size) { IntDomain(0, upper) }, *Array(256) { row })
            val engine = LocalSearchEngine(LocalSearchModel.open(problem))
            var visits = 0L
            val checkpoint = object : LocalSearchCheckpoint {
                override fun shouldPause(moves: Long): Boolean = false
                override fun charge(units: Long) {
                    visits += units
                }
            }

            val params = LocalSearchParams(randomSeed = 7L)
            sequence<Long?> {
                with(engine) {
                    newMinimizeState(LinearObjective(), params, Assumptions.None, null, checkpoint)
                    yield(visits)
                }
            }.filterNotNull().first()
        }

        assertTrue(work.last() < 2 * work.first())
    }

    @Test
    fun `resuming initial repair should preserve its assignment score and next random draw`() {
        val variables = IntArray(64) { it }
        val row = Linear(IntArray(variables.size) { 1 }, variables, LinearOp.GE, 1024)
        val problem = intProblem(Array(variables.size) { IntDomain(0, 15) }, *Array(256) { row })
        val starts = listOf(false, true).map { sliced ->
            val engine = LocalSearchEngine(LocalSearchModel.open(problem))
            var polls = 0
            val stop = ExecutionControl { sliced && ++polls % 3 == 0 }
            val params = LocalSearchParams(randomSeed = 7L, cancellation = stop)
            val checkpoint = LocalSearchCheckpoint { false }

            val state = sequence<LocalSearchState?> {
                with(engine) {
                    yield(newMinimizeState(LinearObjective(), params, Assumptions.None, null, checkpoint))
                }
            }.filterNotNull().first()

            val cost = state.cost
            state.recompute()
            assertEquals(state.cost, cost)
            Triple(state.assignment.snapshot(), cost, state.rng.nextLong())
        }

        assertEquals(starts.first(), starts.last())
    }
}
