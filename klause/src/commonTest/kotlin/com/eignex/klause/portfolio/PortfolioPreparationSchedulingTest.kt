package com.eignex.klause.portfolio

import com.eignex.klause.solver.IncumbentBootstrapSearch
import com.eignex.klause.solver.ReseedGuard
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.ownSearch
import com.eignex.klause.solver.result.LocalSearchStats
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.time.TestTimeSource

class PortfolioPreparationSchedulingTest {
    @Test
    fun `first witness workers should retire after either sibling supplies an incumbent`() {
        for (helperFindsFirst in listOf(false, true)) {
            var helperSlices = 0
            var siblingSlices = 0
            val point = MinimizeResult.BestFound(Sample(BooleanArray(0), LongArray(0)), 0.0,
                TerminationReason.BudgetExhausted)
            val helper = TrackingResumableSearch(null, point.takeIf { helperFindsFirst },
                onRun = { helperSlices++ })
            val sibling = TrackingResumableSearch(null, point, onRun = { siblingSlices++ })
            val workers = listOf(
                trackingWorker("helper", 0, helper).also { it.firstWitnessOnly = true },
                trackingWorker("sibling", 1, sibling),
            )

            val result = Portfolio.thompson(workers).use {
                it.minimize(ExecutionControl { siblingSlices >= 3 })
            }

            assertIs<MinimizeResult.BestFound>(result)
            assertEquals(1, helperSlices)
            assertEquals(3, siblingSlices)
            assertEquals(1, helper.closes)
            assertEquals(1, sibling.closes)
        }
    }

    @Test
    fun `preparation revisits should follow every initial sibling admission`() {
        for (instructions in listOf(false, true)) {
            val order = mutableListOf<Int>()
            val prepared = TrackingResumableSearch(
                null,
                onRun = { order += 0 },
                preparationPending = !instructions,
            )
            val worker = PortfolioWorker.ofMinimize(
                "prepared",
                0,
                countsInstructions = instructions,
                resumable = { prepared },
            ) { _, _, _, _ ->
                error("the retained handle must resume")
            }
            val workers = listOf(
                worker,
                trackingWorker("sibling1", 1, TrackingResumableSearch(null, onRun = { order += 1 })),
                trackingWorker("sibling2", 2, TrackingResumableSearch(null, onRun = { order += 2 })),
            )

            Portfolio.thompson(workers).use { it.minimize(ExecutionControl { order.size >= 4 }) }

            assertEquals(listOf(0, 1, 2, 0), order)
        }
    }

    @Test
    fun `only pending bootstrap should resume before the first incumbent after sibling admission`() {
        for (bootstrapSlices in listOf(0, 1, 2)) {
            val order = mutableListOf<Int>()
            var opened = 0
            var slices = 0
            val tracked = TrackingResumableSearch(null)
            val handle = object : IncumbentBootstrapSearch, ResumableSearch by tracked {
                override val bootstrapPending: Boolean get() = slices < bootstrapSlices
                override fun runSlice(
                    global: ExecutionControl,
                    sliceMillis: Long,
                    sliceNodes: Long,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? {
                    order += 0
                    if (++slices == 2) {
                        onIncumbent(
                            MinimizeResult.BestFound(
                                Sample(BooleanArray(0), LongArray(0)),
                                0.0,
                                TerminationReason.BudgetExhausted,
                            ),
                        )
                    }
                    return null
                }
            }
            val workers = listOf(
                PortfolioWorker.ofMinimize("bootstrap", 0, resumable = {
                    opened++
                    handle
                }) { _, _, _, _ ->
                    error("the retained handle must resume")
                }.also { it.family = ArmFamily.Lns },
            ) + List(2) { sibling ->
                val arm = sibling + 1
                val search = TrackingResumableSearch(null, onRun = { order += arm })
                val siblingHandle = object : ResumableSearch by search {
                    override val stats = SolveStats(ls = LocalSearchStats(moves = SumResult(1.0)))
                }
                trackingWorker("sibling$arm", arm, siblingHandle).also { it.family = ArmFamily.LocalSearch }
            }
            val bandit = fixedBandit(workers.size, arm = 0)

            val result = Portfolio(workers, bandit).use { it.minimize(ExecutionControl { order.size >= 4 }) }

            assertEquals(listOf(0, 1, 2, if (bootstrapSlices == 2) 0 else 1), order)
            assertEquals(bootstrapSlices == 2, result is MinimizeResult.BestFound)
            assertEquals(1, opened)
            assertEquals(1, tracked.closes)
        }
    }

    @Test
    fun `unfinished preparation should rotate after every initial sibling admission`() {
        val order = mutableListOf<Int>()
        val workers = List(3) { arm ->
            val handle = TrackingResumableSearch(null, onRun = { order += arm })
            PortfolioWorker.ofMinimize(
                "preparing$arm",
                arm,
                countsInstructions = true,
                resumable = { handle },
            ) { _, _, _, _ ->
                error("the retained handle must resume")
            }
        }

        Portfolio.thompson(workers).use { it.minimize(ExecutionControl { order.size >= 9 }) }

        assertEquals(listOf(0, 1, 2, 0, 1, 2, 0, 1, 2), order)
    }

    @Test
    fun `bounded preparation should retain pending search across plateau slices`() {
        for (threshold in listOf(1, 3)) {
            var slices = 0
            val worker = PortfolioWorker.ofMinimize(
                "preparing",
                0,
                resumable = {
                    val source = ScriptedSearch({ it == 0 || it == 5 }) { slices++ }
                    ownSearch(object : ResumableSearch by source, ReseedGuard {
                        override val canReseed: Boolean get() = slices >= 6
                    }) {}
                },
            ) { _, _, _, _ -> error("the retained handle must resume") }
                .also { it.restartingSearch = true }

            val result = Portfolio.thompson(listOf(worker), reseedStaleThreshold = threshold).use {
                it.minimize(ExecutionControl { slices >= 6 })
            }

            assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
        }
    }

    @Test
    fun `productive bounded preparation should finish before returning to the bandit`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ it == 0 || it == 5 }) { slices[0]++ }
        val preparing = ownSearch(object : ResumableSearch by source, ReseedGuard {
            override val canReseed: Boolean get() = slices[0] >= 6
            override val canContinuePreparation: Boolean get() = slices[0] < 6
        }) {}
        val workers = listOf(
            trackingWorker("preparing", 0, preparing),
            trackingWorker("preferred", 1, ScriptedSearch({ false }) { slices[1]++ }),
        )
        val bandit = fixedBandit(2, arm = 1)

        val result = Portfolio(workers, bandit).also {
            it.runTimeSource = TestTimeSource()
        }.use {
            it.minimize(ExecutionControl { slices.sum() >= 8 })
        }

        assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
        assertEquals(listOf(6, 2), slices.toList())
    }

    @Test
    fun `minimum shares should precede productive preparation continuation`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ it == 0 || it == 5 }) { slices[0]++ }
        val preparing = ownSearch(object : ResumableSearch by source, ReseedGuard {
            override val canReseed: Boolean get() = false
            override val canContinuePreparation: Boolean get() = true
        }) {}
        val workers = listOf(
            trackingWorker("preparing", 0, preparing),
            trackingWorker("reserved", 1, ScriptedSearch({ false }) { slices[1]++ }),
        )

        val result = Portfolio.thompson(workers, minShares = doubleArrayOf(0.0, 1.0)).use {
            it.minimize(ExecutionControl { slices.sum() >= 8 })
        }

        assertEquals(999.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
        assertEquals(listOf(1, 7), slices.toList())
    }
}
