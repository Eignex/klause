package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.UnivariateBandit
import com.eignex.kumulant.core.StatState
import com.eignex.kumulant.core.StateList
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioSchedulingLocalSearchTest {
    @Test
    fun `plateaued local search should cede the run to backtrack however many local search arms there are`() {
        val clock = TestTimeSource()
        val slices = IntArray(5)
        val workers = List(5) { arm ->
            trackingWorker("arm$arm", arm, ScriptedSearch({ arm == 0 && it == 0 }) {
                slices[arm]++
                clock += 1.milliseconds
            })
                .also { if (arm > 0) it.family = ArmFamily.LocalSearch }
        }

        Portfolio.thompson(workers).also { it.runTimeSource = clock }
            .use { it.minimize(ExecutionControl { slices.sum() >= 1_000 }) }

        assertEquals(1_000, slices.sum())
        assertTrue(slices[0] > slices.sum() / 2, "backtrack ran ${slices[0]} of ${slices.sum()} slices")
    }

    @Test
    fun `violation progress followed by stagnation should cede time before an accepted incumbent`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ false }) { slices[1]++ }
        val heuristic = object : ResumableSearch by source {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = if (slices[1] < 3) 10.0 else 5.0,
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ false }) { slices[0]++ }),
            PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                    _,
                    _,
                    _,
                    _,
                ->
                error("the retained handle must resume")
            },
        )

        val result = Portfolio.thompson(workers, seed = 3L).use {
            it.minimize(ExecutionControl { slices.sum() >= 200 })
        }

        assertIs<MinimizeResult.Unknown>(result)
        assertTrue(slices[0] > 2 * slices[1], "complete search ran ${slices[0]} of ${slices.sum()} slices")
    }

    @Test
    fun `lower violation after an incumbent should cede time to complete search`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ false }) { slices[1]++ }
        val heuristic = object : ResumableSearch by source {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = 100.0 / (slices[1] + 1),
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ it == 0 }) { slices[0]++ })
                .also { it.restartingSearch = true },
            PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                    _,
                    _,
                    _,
                    _,
                ->
                error("the retained handle must resume")
            },
        )

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 200 })
        }

        assertIs<MinimizeResult.BestFound>(result)
        assertTrue(slices[0] > 2 * slices[1], "complete search ran ${slices[0]} of ${slices.sum()} slices")
    }

    @Test
    fun `local search objective improvements should still earn share during the improvement phase`() {
        val slices = IntArray(2)
        val source = ScriptedSearch({ it > 0 }, start = 500.0) { slices[1]++ }
        val heuristic = object : ResumableSearch by source {
            override val stats: SolveStats
                get() = SolveStats(
                    ls = LocalSearchStats(
                        moves = SumResult(slices[1] * 10.0),
                        incumbentViolation = 100.0 / (slices[1] + 1),
                    ),
                )
        }
        val workers = listOf(
            trackingWorker("complete", 0, ScriptedSearch({ it == 0 }, start = 1_000.0) { slices[0]++ })
                .also { it.restartingSearch = true },
            PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                    _,
                    _,
                    _,
                    _,
                ->
                error("the retained handle must resume")
            },
        )

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 200 })
        }

        assertTrue(assertIs<MinimizeResult.BestFound>(result).objectiveValue < 500.0)
        assertTrue(slices[1] > 2 * slices[0], "local search ran ${slices[1]} of ${slices.sum()} slices")
    }

    @Test
    fun `cancelled heuristic initialization should preserve feasibility feedback regardless of charged work`() {
        val schedules = listOf(0L, 17L).map { initialWork ->
            val visits = ArrayList<Int>()
            var moves = 0
            val source = ScriptedSearch({ false }) {
                visits += 1
                moves++
            }
            val heuristic = object : ResumableSearch by source {
                override val stats: SolveStats
                    get() = SolveStats(ls = LocalSearchStats(moves = SumResult(moves * 10.0)))
            }
            val workers = listOf(
                trackingWorker("complete", 0, ScriptedSearch({ false }) { visits += 0 }),
                PortfolioWorker.ofMinimize("heuristic", 1, countsInstructions = true, resumable = { heuristic }) {
                        _,
                        _,
                        _,
                        _,
                    ->
                    error("the retained handle must resume")
                },
                PortfolioWorker.ofMinimize("opening", 2, countsInstructions = true, resumable = {
                    visits += 2
                    throw SearchInitializationCancelled(SolveStats.EMPTY, initialWork)
                }) { _, _, _, _ -> error("cancelled initialization must retire") },
            )
            val bandit = object : UnivariateBandit {
                override val nbrArms = workers.size
                override val random = Random(3)
                override fun choose() = 0
                override fun update(armIndex: Int, value: Double, weight: Double) = Unit
                override fun reset() = Unit
                override fun exportState(): StatState = StateList(emptyList())
                override fun validateState(state: StatState) = Unit
                override fun restoreState(state: StatState) = Unit
            }

            Portfolio(workers, bandit).also { it.runTimeSource = TestTimeSource() }.use {
                it.minimize(ExecutionControl { visits.size >= 200 })
            }
            visits
        }

        assertEquals(schedules.first(), schedules.last())
    }

    @Test
    fun `a resumable satisfaction walk closing the violation gap should respect its faster peer`() {
        val clock = TestTimeSource()
        val turns = mutableListOf<Long>()
        val workers = List(2) { arm ->
            val handle = object : ResumableSolve {
                override val isDone: Boolean get() = false
                override var work = 0L
                    private set
                override val stats: SolveStats
                    get() {
                        val violation = if (arm == 0) 10.0 else if (work < 2L) 100.0 else 1.0
                        return SolveStats(ls = LocalSearchStats(
                            moves = SumResult(work.toDouble()),
                            incumbentViolation = violation,
                        ))
                    }

                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                    turns += sliceMillis
                    clock += sliceMillis.milliseconds
                    work += if (arm == 0) 100L else 1L
                    return null
                }
            }
            PortfolioWorker.ofSolve("walk$arm", arm, countsInstructions = true, resumable = { handle }) { _, _ ->
                error("the retained handle must run")
            }
        }

        Portfolio(workers, fixedBandit(2, 1), lsInstructionsPerWork = 1.0).also { it.runTimeSource = clock }.use {
            it.solve(ExecutionControl { turns.size >= 4 })
        }

        assertTrue(turns[3] <= turns.first())
    }

    @Test
    fun `stagnant feasibility search should cede family share regardless of the local search arm count`() {
        for (locals in listOf(1, 8)) {
            val slices = IntArray(locals + 1)
            val workers = List(locals + 1) { arm ->
                PortfolioWorker.ofSolve("arm$arm", arm) { _, _ ->
                    slices[arm]++
                    SolveResult.Unknown(TerminationReason.BudgetExhausted)
                }.also { if (arm > 0) it.family = ArmFamily.LocalSearch }
            }

            Portfolio.thompson(workers, seed = 3L).use { it.solve(ExecutionControl { slices.sum() >= 1_000 }) }

            val localShare = slices.drop(1).sum().toDouble() / slices.sum()
            assertTrue(localShare < 0.35, "$locals local search arms took $localShare of the segments")
        }
    }

    @Test
    fun `stagnant local search on a finite csp prior should cede turns to backtrack peers`() {
        val slices = IntArray(5)
        val workers = List(5) { arm ->
            if (arm == 0) {
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = false
                    override val stats: SolveStats
                        get() = SolveStats(
                            ls = LocalSearchStats(
                                moves = SumResult(0.0),
                                incumbentViolation = 10.0,
                            ),
                        )
                    override val work: Long get() = 0L
                    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                        slices[0]++
                        return null
                    }
                }
                PortfolioWorker.ofSolve("ls", 0, countsInstructions = true, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }.also { it.family = ArmFamily.LocalSearch }
            } else {
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = false
                    override val stats: SolveStats get() = SolveStats.EMPTY
                    override var work: Long = 0L
                        private set
                    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                        slices[arm]++
                        work += 10L
                        return null
                    }
                }
                PortfolioWorker.ofSolve("bt$arm", arm, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }
            }
        }
        val profile = ProblemProfile(ProblemClass.FiniteCp, optimizing = false, wide = false, scheduling = false)

        Portfolio.thompson(workers, seed = 3L, profile = profile, baseSliceWork = 10L, maxSliceWork = 10L,
            sliceGrowth = 1.0).also { it.runTimeSource = TestTimeSource() }.use {
            it.solve(ExecutionControl { slices.sum() >= 200 })
        }

        val localShare = slices[0].toDouble() / slices.sum()
        assertTrue(localShare < 0.30, "stagnant local search took $localShare of ${slices.sum()} slices")
    }
}
