package com.eignex.klause.localsearch.strategy

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.RestartPolicy
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FeasibilityJumpTest {

    @Test
    fun `successful perturbations should restart their window and re-anchor after rewind`() {
        val problem = Problem(1, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(Lit.make(0, false)))))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(bools = booleanArrayOf(true))
        val perturbation: (LocalSearchState) -> Move? = StallPerturbation(2)
        assertNull(perturbation(state))
        state.tabu.step = 2L
        assertEquals(Move.BoolFlip(0), perturbation(state))
        state.tabu.step = 3L
        assertNull(perturbation(state))
        state.tabu.step = 0L
        assertNull(perturbation(state))
        state.tabu.step = 1L
        assertNull(perturbation(state))
        state.tabu.step = 2L

        assertEquals(Move.BoolFlip(0), perturbation(state))
    }

    @Test
    fun `stall kicks should preserve maintained Boolean outputs`() {
        for (defined in listOf(false, true)) {
            val problem = boolProblem(1, Clause(intArrayOf(Lit.make(0, false))))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            if (defined) {
                val folds = listOf(BoolFoldDefinition(0, intArrayOf(), true))
                state.invariants = assertNotNull(DefinitionalSweep.infer(problem, boolFolds = folds)).network(0, 1)
            }
            state.assignAndRecompute(bools = booleanArrayOf(true))
            val perturbation = StallPerturbation(1)
            assertNull(perturbation(state))
            state.tabu.step++

            val move = perturbation(state)

            assertEquals(if (defined) null else Move.BoolFlip(0), move)
        }
    }

    @Test
    fun `feasibility jump satisfaction should escalate weights at a local minimum without restarting`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 4),
        )
        var restarts = 0
        val noRestart = object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int) = false
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                restarts++
                state.assignment.setInt(0, 0)
                state.assignment.setInt(1, 0)
                state.recompute()
            }
        }
        val engine = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = FeasibilityJump(perturbAfter = 200),
            restartPolicy = noRestart,
            greedyRepairOnRestart = false,
        )
        val start = Sample(BooleanArray(0), longArrayOf(0, 0))

        val result = engine.solve(
            LocalSearchParams(randomSeed = 1L, maxInstructions = 50, initialAssignment = start),
            null,
        )

        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(2L, sat.assignment.intValue(0))
        assertEquals(2L, sat.assignment.intValue(1))
        assertEquals(0, restarts)
    }

    @Test
    fun `feasibility jump optimization should escalate weights at an infeasible local minimum without restarting`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 4),
        )
        var restarts = 0
        val noRestart = object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int) = false
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                restarts++
                state.assignment.setInt(0, 0)
                state.assignment.setInt(1, 0)
                state.recompute()
            }
        }
        val engine = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = FeasibilityJump(perturbAfter = 200),
            restartPolicy = noRestart,
            greedyRepairOnRestart = false,
        )
        val start = Sample(BooleanArray(0), longArrayOf(0, 0))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))

        val best = engine.improvements(
            objective,
            LocalSearchParams(randomSeed = 1L, maxInstructions = 50, initialAssignment = start),
            null,
        ).filterNotNull().firstOrNull()

        val found = assertIs<MinimizeResult.BestFound>(best)
        assertEquals(4.0, found.objective)
        assertEquals(0, restarts)
    }

    @Test
    fun `feasibility jump should fire stall perturbation after consecutive local minima`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 2)),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2),
        )
        var restarts = 0
        val noRestart = object : RestartPolicy {
            override fun shouldRestart(stepsSinceLastRestart: Int) = false
            override fun restart(state: LocalSearchState, bestSoFar: Sample?) {
                restarts++
            }
        }
        var kicks = 0
        val base = FeasibilityJump(perturbAfter = 3)
        val observed = base.copy(perturbation = { state ->
            base.perturbation?.invoke(state)?.also { kicks++ }
        })
        val engine = LocalSearchEngine(
            LocalSearchModel.open(problem),
            strategy = observed,
            restartPolicy = noRestart,
            greedyRepairOnRestart = false,
        )
        val start = Sample(BooleanArray(0), longArrayOf(1))

        val result = engine.solve(
            LocalSearchParams(randomSeed = 1L, maxInstructions = 20, initialAssignment = start),
            null,
        )

        assertIs<SolveResult.Unknown>(result)
        assertEquals(0, restarts)
        assertTrue(kicks > 0)
    }
}
