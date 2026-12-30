package com.eignex.klause.localsearch

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.objectiveBoundOverlay
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.strategy.FeasibilityJump
import com.eignex.klause.localsearch.strategy.ProbSat
import com.eignex.klause.localsearch.strategy.WalkSat
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchOptimizeWalkTest {
    @Test
    fun `pausing a scheduled decay resumes the same pick without publishing partial weights`() {
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = boolProblem(2, *Array<Factor>(2049) { clause })
        val seed = DoubleArray(problem.numFactors) { 5.0 }
        val warm = WarmState().also { it.factorWeights = seed.copyOf() }
        var live = doubleArrayOf()
        val strategy = FeasibilityJump(weightDecay = 0.5).copy(perturbation = {
            live = it.weights.factorWeights
            Move.BoolFlip(if (it.step == 0L) 1 else 0)
        })
        val search = LocalSearchEngine(LocalSearchModel.open(problem), strategy)
        val params = LocalSearchParams(
            randomSeed = 7L,
            maxFlips = 3L,
            initialAssignment = Sample(BooleanArray(2), longArrayOf()),
        )
        val stop = ExecutionControl { live.firstOrNull() == 3.0 && live.last() == 5.0 }

        search.resumable(LinearObjective(), params, warm).use { handle ->
            assertNull(handle.runSlice(stop, Long.MAX_VALUE, -1L) {})
            assertContentEquals(seed, warm.factorWeights)

            assertIs<MinimizeResult.BestFound>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }
        assertContentEquals(DoubleArray(seed.size) { 4.0 }, warm.factorWeights)
    }

    @Test
    fun `cancelling a local minimum bump leaves the last completed weights intact`() {
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = boolProblem(1, *Array<Factor>(513) { clause })
        val seed = DoubleArray(problem.numFactors) { 5.0 }
        val warm = WarmState().also { it.factorWeights = seed.copyOf() }
        var live = doubleArrayOf()
        val strategy = FeasibilityJump(weightDecay = 1.0).copy(
            sources = emptyList(),
            perturbation = {
                live = it.weights.factorWeights
                null
            },
        )
        val search = LocalSearchEngine(LocalSearchModel.open(problem), strategy)
        val params = LocalSearchParams(
            randomSeed = 7L,
            maxFlips = 1L,
            initialAssignment = Sample(booleanArrayOf(false), longArrayOf()),
            cancellation = ExecutionControl { live.firstOrNull() == 6.0 && live.last() == 5.0 },
        )

        val result = search.improvements(LinearObjective(), params, warm).last()

        assertEquals(TerminationReason.Cancelled, assertIs<MinimizeResult.Unknown>(result).reason)
        assertContentEquals(seed, warm.factorWeights)
    }

    @Test
    fun `ratchet strategies should maximize a positive objective with negative internal sum`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(3, 9), IntDomain(3, 9)),
            factors = listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 6),
                Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0),
            ),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(-1L, 0L))
        val params = LocalSearchParams(maxFlips = 500L, randomSeed = 1L)

        for (strategy in listOf(ProbSat(), WalkSat(), FeasibilityJump())) {
            val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
            val solver = LocalSearchSolver(overlay, strategy).apply { objectiveBound = bound }

            val best = assertIs<MinimizeResult.BestFound>(solver.minimize(objective, params))

            val x = best.assignment.intValue(0)
            val y = best.assignment.intValue(1)
            assertTrue(x in 3L..9L && y in 3L..9L)
            assertTrue(x + y >= 6L)
            assertNotEquals(x, y)
            assertEquals(9L, x)
            assertEquals(-9.0, best.objective)
        }
    }

    @Test
    fun `ratchet walk should reach optimum when objective constant is 2 to the 53`() {
        val problem = intProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            IntDomain(0, 3), IntDomain(0, 3),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L), constant = 1L shl 53)
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val solver = LocalSearchSolver(overlay, ProbSat()).apply { objectiveBound = bound }
        val params = LocalSearchParams(
            maxFlips = 200L,
            randomSeed = 1L,
            initialAssignment = Sample(BooleanArray(0), longArrayOf(2L, 1L)),
        )

        val best = assertIs<MinimizeResult.BestFound>(solver.minimize(objective, params))

        assertEquals(1L, best.assignment.intValue(0) + best.assignment.intValue(1))
    }

    @Test
    fun `ratchet walk should reach exact optimum when adjacent objectives share a rounded double`() {
        val problem = intProblem(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 0),
            IntDomain(0, 3), IntDomain(0, 3),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L), constant = 1L shl 53)
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val solver = LocalSearchSolver(overlay, ProbSat()).apply { objectiveBound = bound }
        val params = LocalSearchParams(
            maxFlips = 200L,
            randomSeed = 1L,
            initialAssignment = Sample(BooleanArray(0), longArrayOf(2L, 2L)),
        )

        val best = assertIs<MinimizeResult.BestFound>(solver.minimize(objective, params))

        assertEquals(0L, best.assignment.intValue(0) + best.assignment.intValue(1))
    }

    @Test
    fun `ratchet walk should reach optimum with Boolean weights above 2 to the 53`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            factors = listOf(
                Clause(intArrayOf(Lit.make(0, true))),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L shl 53), intCoefficients = longArrayOf(1L, 1L))
        val (overlay, bound) = assertNotNull(objectiveBoundOverlay(problem.bake(), objective))
        val solver = LocalSearchSolver(overlay, ProbSat()).apply { objectiveBound = bound }
        val params = LocalSearchParams(
            maxFlips = 200L,
            randomSeed = 1L,
            initialAssignment = Sample(booleanArrayOf(true), longArrayOf(2L, 1L)),
        )

        val best = assertIs<MinimizeResult.BestFound>(solver.minimize(objective, params))

        assertTrue(best.assignment.boolValue(0))
        assertEquals(1L, best.assignment.intValue(0) + best.assignment.intValue(1))
    }
}
