package com.eignex.klause.localsearch

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.schedule.ScheduleBundle
import com.eignex.klause.localsearch.schedule.WeightSchedule
import com.eignex.klause.localsearch.strategy.FeasibilityJump
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchSatisfyWalkTest {
    @Test
    fun `a local minimum can pause in each weight pass and resume without repeating the pick`() {
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = boolProblem(1, *Array<Factor>(2049) { clause })
        val params = LocalSearchParams(
            randomSeed = 7L,
            maxFlips = 1L,
            initialAssignment = Sample(booleanArrayOf(false), longArrayOf()),
        )
        for (decayFirst in listOf(true, false)) {
            val schedule = WeightSchedule(relaxKeep = 0.5, relaxBeforeBump = decayFirst)
            val seed = DoubleArray(problem.numFactors) { 5.0 }
            val warm = WarmState().also { it.factorWeights = seed.copyOf() }
            var live = doubleArrayOf()
            var picks = 0
            val strategy = FeasibilityJump().copy(
                sources = emptyList(),
                schedule = ScheduleBundle(weights = schedule),
                perturbation = {
                    live = it.weights.factorWeights
                    picks++
                    null
                },
            )
            val search = LocalSearchEngine(LocalSearchModel.open(problem), strategy)
            val intermediate = if (decayFirst) 3.0 else 6.0
            val finalWeight = if (decayFirst) 4.0 else 3.5

            search.resumableSolve(params, warm).use { handle ->
                for (target in listOf(intermediate, finalWeight)) {
                    val stop = ExecutionControl { live.any { it == target } && live.any { it != target } }
                    assertNull(handle.runSlice(stop, Long.MAX_VALUE, -1L))
                    assertContentEquals(seed, warm.factorWeights)
                }
                assertIs<SolveResult.Unknown>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
            }

            assertEquals(1, picks)
            assertContentEquals(DoubleArray(seed.size) { finalWeight }, warm.factorWeights)
        }
    }

    @Test
    fun `a scheduled bump resumes before the next candidate is scored`() {
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = boolProblem(2, *Array<Factor>(2049) { clause })
        var live = doubleArrayOf()
        val strategy = FeasibilityJump(weightDecay = 1.0).copy(perturbation = {
            live = it.weights.factorWeights
            Move.BoolFlip(if (it.step == 0L) 1 else 0)
        })
        val search = LocalSearchEngine(LocalSearchModel.open(problem), strategy)
        val params = LocalSearchParams(
            randomSeed = 7L,
            maxFlips = 3L,
            initialAssignment = Sample(BooleanArray(2), longArrayOf()),
        )
        val warm = WarmState()
        val stop = ExecutionControl { live.any { it == 2.0 } && live.any { it == 1.0 } }

        search.resumableSolve(params, warm).use { handle ->
            assertNull(handle.runSlice(stop, Long.MAX_VALUE, -1L))
            assertNull(warm.factorWeights)

            assertIs<SolveResult.Sat>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        }
        assertContentEquals(DoubleArray(problem.numFactors) { 2.0 }, warm.factorWeights)
    }

    @Test
    fun `cancelling sparse decay without a checkpoint leaves the warm weights intact`() {
        val problem = boolProblem(1, *Array<Factor>(513) { Clause(intArrayOf(Lit.make(0, it == 0))) })
        val seed = DoubleArray(problem.numFactors) { 5.0 }
        val warm = WarmState().also { it.factorWeights = seed.copyOf() }
        var live = doubleArrayOf()
        val strategy = FeasibilityJump(weightDecay = 0.5).copy(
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
            cancellation = ExecutionControl { live.firstOrNull() == 3.0 && live.last() == 5.0 },
        )

        search.solve(params, warm)

        assertContentEquals(seed, warm.factorWeights)
    }

    @Test
    fun `bounded polling observes partial decay less often than a direct stop control`() {
        val clause = Clause(intArrayOf(Lit.make(0, true)))
        val problem = boolProblem(1, *Array<Factor>(2049) { clause })

        fun polls(bounded: Boolean): Int {
            var live = doubleArrayOf()
            var observed = 0
            val stop = ExecutionControl {
                if (live.firstOrNull() == 3.0 && live.last() == 5.0) observed++
                false
            }
            val strategy = FeasibilityJump(weightDecay = 0.5).copy(
                sources = emptyList(),
                perturbation = {
                    live = it.weights.factorWeights
                    null
                },
            )
            val search = LocalSearchEngine(LocalSearchModel.open(problem), strategy)
            val warm = WarmState().also { it.factorWeights = DoubleArray(problem.numFactors) { 5.0 } }
            val params = LocalSearchParams(
                randomSeed = 7L,
                maxFlips = 1L,
                initialAssignment = Sample(booleanArrayOf(false), longArrayOf()),
                cancellation = if (bounded) stop.withBoundedPolling() else stop,
            )

            search.solve(params, warm)
            return observed
        }

        val bounded = polls(true)

        assertTrue(bounded > 0 && bounded < polls(false))
    }

    @Test
    fun `zero feedback refutations should back off exponentially instead of spinning`() {
        val problem = boolProblem(2)
        fun refutationCalls(maxFlips: Long): Pair<SolveResult, Int> {
            var calls = 0
            val search = LocalSearchEngine(
                LocalSearchModel.open(problem),
                completion = CandidateCompletion { _, _ ->
                    calls++
                    Completion.Refuted(work = 1L)
                },
            )
            return search.solve(LocalSearchParams(randomSeed = 0L, maxFlips = maxFlips), null) to calls
        }

        val (shortResult, shortCalls) = refutationCalls(maxFlips = 256L)
        val (longResult, longCalls) = refutationCalls(maxFlips = 4_096L)

        assertIs<SolveResult.Unknown>(shortResult)
        assertIs<SolveResult.Unknown>(longResult)
        assertTrue(shortCalls > 0)
        assertTrue(longCalls >= shortCalls)
        assertTrue(longCalls < shortCalls * 4, "shortCalls=$shortCalls longCalls=$longCalls")
    }
}
