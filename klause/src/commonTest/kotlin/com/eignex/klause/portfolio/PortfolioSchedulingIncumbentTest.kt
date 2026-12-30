package com.eignex.klause.portfolio

import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioSchedulingIncumbentTest {
    @Test
    fun `an accepted incumbent should end feasibility elapsed coverage`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val workers = listOf(
            trackingWorker(
                "complete",
                0,
                ScriptedSearch({ false }) {
                    elapsed[0] += 10L
                    clock += 10.milliseconds
                },
            ),
            trackingWorker(
                "improver",
                1,
                ScriptedSearch({ true }) {
                    elapsed[1] += 500L
                    clock += 500.milliseconds
                },
            ).also { it.family = ArmFamily.LocalSearch },
        )
        var checks = 0
        val portfolio = Portfolio.thompson(workers, seed = 3L, witnessCheck = { _, _ ->
            checks++
            null
        }).also { it.runTimeSource = clock }

        val result = portfolio.use { it.minimize(ExecutionControl { elapsed.sum() >= 6_000L }) }

        assertIs<MinimizeResult.BestFound>(result)
        assertTrue(checks > 0)
        assertTrue(elapsed[0] < 500L)
    }

    @Test
    fun `the arm that found the first solution should lose its lead to the arm improving it`() {
        val slices = IntArray(2)
        val finder = ScriptedSearch({ it == 0 }, start = 1_000.0) { slices[0]++ }
        val improver = ScriptedSearch({ it > 0 }, start = 500.0) { slices[1]++ }
        val workers = listOf(trackingWorker("finder", 0, finder), trackingWorker("improver", 1, improver))
        var polls = 0

        Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 100 })
        }

        assertTrue(slices[1] > 3 * slices[0], "finder ${slices[0]} slices, improver ${slices[1]}")
    }

    @Test
    fun `the first incumbent should admit improvement variants at their base allowance`() {
        val slices = IntArray(2)
        val variant = ScriptedSearch({ true }, start = 500.0) { slices[1]++ }
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 2 }) { slices[0]++ }),
            trackingWorker("variant", 1, variant).also { it.improvementOnly = true },
        )

        val result = Portfolio.thompson(workers, baseSliceWork = 7L).use {
            it.minimize(ExecutionControl { slices[1] >= 1 })
        }

        assertEquals(499.0, assertIs<MinimizeResult.WithSample>(result).objectiveValue)
        assertEquals(7L, variant.work)
        assertEquals(listOf(3, 1), slices.toList())
    }

    @Test
    fun `retiring the first solution pool should admit deferred arms`() {
        val unfinished = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.BudgetExhausted))
        val witness = Sample(BooleanArray(0), LongArray(0))
        val deferred = TrackingResumableSearch(MinimizeResult.Optimal(witness, 3.0))
        val workers = listOf(
            trackingWorker("unfinished", 0, unfinished),
            trackingWorker("deferred", 1, deferred).also { it.improvementOnly = true },
        )

        val result = Portfolio.thompson(workers).use { it.minimize() }

        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
    }

    @Test
    fun `deferred variants should preserve the first solution family schedule`() {
        val schedules = listOf(0, 4, 8).map { variants ->
            val chosen = ArrayList<Int>()
            val workers = List(variants + 2) { arm ->
                PortfolioWorker.ofSolve("arm$arm", arm) { _, _ ->
                    chosen += arm
                    SolveResult.Unknown(TerminationReason.BudgetExhausted)
                }.also {
                    if (arm > 0) it.family = ArmFamily.LocalSearch
                    it.improvementOnly = arm >= 2
                }
            }

            Portfolio.thompson(workers, seed = 3L).use { it.solve(ExecutionControl { chosen.size >= 100 }) }
            chosen
        }

        assertEquals(schedules.first(), schedules[1])
        assertEquals(schedules.first(), schedules[2])
    }

    @Test
    fun `the first incumbent should release a feasibility only reservation`() {
        for (feasibilityOnly in listOf(false, true)) {
            val clock = TestTimeSource()
            val reached = ArrayList<Int>()
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) {
                    reached += 0
                    clock += 1.milliseconds
                }),
                trackingWorker("improver", 1, TrackingResumableSearch(null, onRun = {
                    reached += 1
                    clock += 1.milliseconds
                })),
            ).onEach { it.restartingSearch = true }
            val bandit = fixedBandit(2, arm = 1)

            Portfolio(workers, bandit, minShares = doubleArrayOf(1.0, 0.0)).also {
                it.runTimeSource = clock
            }.use {
                it.reserveBeforeIncumbentOnly = feasibilityOnly
                it.minimize(ExecutionControl { reached.size >= 4 })
            }

            assertEquals(listOf(0, 0, 1, if (feasibilityOnly) 1 else 0), reached)
        }
    }

    @Test
    fun `incumbent probes should continue only after earning progress`() {
        for (productive in listOf(false, true)) {
            val reached = ArrayList<Int>()
            val probe = ScriptedSearch({ productive && it == 0 }, start = 500.0) { reached += 1 }
            val workers = listOf(
                trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { reached += 0 }),
                trackingWorker("probe", 1, probe),
            )
            val bandit = fixedBandit(2, arm = 1)

            val result = Portfolio(workers, bandit, maxSliceWork = 5_000L).also {
                it.runTimeSource = TestTimeSource()
            }.use {
                it.incumbentProbeArms = setOf(1)
                it.minimize(ExecutionControl { reached.size >= 16 })
            }

            assertIs<MinimizeResult.BestFound>(result)
            if (productive) {
                assertEquals(listOf(0, 0) + List(14) { 1 }, reached)
            } else {
                assertEquals(listOf(0, 0), reached.takeLast(2))
            }
        }
    }

    @Test
    fun `incumbent probes should retain feasibility work before a witness`() {
        val slices = IntArray(2)
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ false }) { slices[0]++ }),
            trackingWorker("probe", 1, ScriptedSearch({ it == 2 }) { slices[1]++ }),
        )

        val result = Portfolio.thompson(workers, minShares = doubleArrayOf(0.0, 1.0)).use {
            it.incumbentProbeArms = setOf(1)
            it.minimize(ExecutionControl { slices.sum() >= 5 })
        }

        assertIs<MinimizeResult.BestFound>(result)
        assertEquals(4, slices[1])
    }
}
