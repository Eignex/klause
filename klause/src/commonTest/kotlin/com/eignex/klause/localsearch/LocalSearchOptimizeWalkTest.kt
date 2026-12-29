package com.eignex.klause.localsearch

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.strategy.FeasibilityJump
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
import kotlin.test.assertNull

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
}
