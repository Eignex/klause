package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class PortfolioSchedulingTest {
    @Test
    fun `atomic optimization opening should survive an expired probe`() {
        val clock = TestTimeSource()
        val slices = mutableListOf<Long>()
        val finished = MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
        val handle = object : SlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult {
                slices += slice.millis
                return finished
            }
        }
        val optimizer = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(handle) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                clock += 2.seconds
                if (params.cancellation()) throw SearchInitializationCancelled(SolveStats.EMPTY, 1)
                return handle
            }
        }
        val native = PortfolioWorker.of(
            "native", 0, StatelessSession(optimizer), BacktrackParams(randomSeed = 0L), objective = LinearObjective(),
        ).also { it.atomicOptimizationOpening = true }
        val peer = trackingWorker(
            "peer", 1, TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.Cancelled)),
        )

        Portfolio.thompson(listOf(native, peer), baseSliceMillis = 1).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 10.seconds))
        }

        assertTrue(slices.single() > 0L)
    }

    @Test
    fun `complete search should reach improvements beyond non improving segments`() {
        for (restarting in listOf(false, true)) {
            for (threshold in listOf(1, 3)) {
                var slices = 0
                val worker = PortfolioWorker.ofMinimize(
                    "complete",
                    0,
                    resumable = { ScriptedSearch({ it == 0 || it == 5 }) { slices++ } },
                ) { _, _, _, _ -> error("the retained handle must resume") }
                    .also { it.restartingSearch = restarting }

                val result = Portfolio.thompson(listOf(worker), reseedStaleThreshold = threshold).use {
                    it.minimize(ExecutionControl { slices >= 10 })
                }

                assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
            }
        }
    }

    @Test
    fun `twelve useless arms should take a small share of the run`() {
        assertUselessArmShare(12)
    }

    private fun assertUselessArmShare(useless: Int) {
        val slices = IntArray(useless + 1)
        val workers = List(useless + 1) { arm ->
            trackingWorker("arm$arm", arm, ScriptedSearch({ arm == 0 }) { slices[arm]++ })
        }
        var polls = 0

        Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 1_000 })
        }

        val share = slices.drop(1).sum().toDouble() / slices.sum()
        assertTrue(slices.sum() > workers.size)
        assertTrue(share < 0.05, "$useless useless arms took $share of the slices")
    }

    @Test
    fun `a silent complete arm should reach its first witness despite a competing bandit preference`() {
        val clock = TestTimeSource()
        val slices = IntArray(2)
        val workers = listOf(
            trackingWorker("preferred", 0, ScriptedSearch({ false }) {
                slices[0]++
                clock += 10.milliseconds
            }),
            trackingWorker("finder", 1, ScriptedSearch({ it == 2 }) {
                slices[1]++
                clock += 10.milliseconds
            }),
        )
        val bandit = fixedBandit(2, arm = 0)

        val result = Portfolio(workers, bandit).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { slices.sum() >= 8 })
        }

        assertEquals(999.0, assertIs<MinimizeResult.WithSample>(result).objectiveValue)
    }

    @Test
    fun `complete workers should receive elapsed opportunity despite heterogeneous segment costs`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val visits = IntArray(3)
        val costs = longArrayOf(10L, 100L, 500L)
        val workers = List(3) { arm ->
            val source = ScriptedSearch({ false }) {
                visits[arm]++
                elapsed[arm] += costs[arm]
                clock += costs[arm].milliseconds
            }
            val handle = object : ResumableSearch by source {
                override val stats: SolveStats
                    get() = if (arm == 2) {
                        SolveStats(
                            ls = LocalSearchStats(
                                moves = SumResult(visits[arm] * 10.0),
                                incumbentViolation = 1.0 / (visits[arm] + 1),
                            ),
                        )
                    } else {
                        SolveStats.EMPTY
                    }
            }
            if (arm == 2) {
                PortfolioWorker.ofMinimize(
                    "heuristic",
                    arm,
                    countsInstructions = true,
                    resumable = { handle },
                ) { _, _, _, _ -> error("the retained handle must resume") }
            } else {
                trackingWorker("arm$arm", arm, handle)
            }
        }

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { elapsed.sum() >= 6_000L })
        }

        assertIs<MinimizeResult.Unknown>(result)
        val owed = (elapsed.sum() - 2_000L) / 4
        assertTrue(elapsed[0] >= owed - costs.max(), "cheap complete worker received ${elapsed[0]} ms, owed $owed")
        assertTrue(elapsed[1] >= owed - costs.max(), "costly complete worker received ${elapsed[1]} ms, owed $owed")
        assertTrue(visits[0] > visits[1])
        assertTrue(elapsed[2] > 0L)
    }

    @Test
    fun `finished complete workers should leave elapsed coverage to their live siblings`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(3)
        val finished = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.BudgetExhausted), onRun = {
            elapsed[0] += 250L
            clock += 250.milliseconds
        })
        val workers = listOf(
            trackingWorker("finished", 0, finished),
            trackingWorker(
                "live",
                1,
                ScriptedSearch({ false }) {
                    elapsed[1] += 10L
                    clock += 10.milliseconds
                },
            ),
            trackingWorker(
                "heuristic",
                2,
                ScriptedSearch({ false }) {
                    elapsed[2] += 500L
                    clock += 500.milliseconds
                },
            ).also { it.family = ArmFamily.LocalSearch },
        )

        Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { elapsed.sum() >= 6_000L })
        }

        assertEquals(250L, elapsed[0])
        assertEquals(1, finished.closes)
        assertTrue(elapsed[1] >= (elapsed[1] + elapsed[2] - 2_000L) / 2 - 500L)
        assertTrue(elapsed[2] > 0L)
    }

    @Test
    fun `repeated heuristic preparation should preserve elapsed opportunity for silent complete search`() {
        val clock = TestTimeSource()
        val elapsed = LongArray(2)
        val complete = TrackingResumableSearch(null, onRun = {
            elapsed[0] += 10L
            clock += 10.milliseconds
        })
        val preparing = TrackingResumableSearch(null, onRun = {
            elapsed[1] += 500L
            clock += 500.milliseconds
        }, preparationPending = true)
        val workers = listOf(
            trackingWorker("complete", 0, complete),
            trackingWorker("preparing", 1, preparing).also { it.family = ArmFamily.LocalSearch },
        )

        val result = Portfolio.thompson(workers, seed = 3L).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { elapsed.sum() >= 6_000L })
        }

        assertIs<MinimizeResult.Unknown>(result)
        assertTrue(elapsed[0] >= (elapsed.sum() - 2_000L) / 2 - 500L)
        assertEquals(1, complete.closes)
        assertEquals(1, preparing.closes)
    }

    @Test
    fun `an arm raising the proven floor should take more of the run than one doing nothing`() {
        val slices = IntArray(3)
        val floor = SharedObjectiveBound()
        floor.publish(0.0)
        val pools = SharedPools(clauses = null, cuts = null, bounds = floor)
        val finder = ScriptedSearch({ it == 0 }) { slices[0]++ }
        val raiser = ScriptedSearch({ false }) {
            slices[1]++
            pools.contributions.note(Contribution.Floor, 1, floor.publish(floor.current() + 1.0))
        }
        val idle = ScriptedSearch({ false }) { slices[2]++ }
        val workers = listOf(finder, raiser, idle).mapIndexed { arm, search ->
            trackingWorker("arm$arm", arm, search).also {
                it.sharedPools = pools
                it.sharing = setOf(Contribution.Floor)
            }
        }
        var polls = 0

        Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 300 })
        }

        assertTrue(slices[1] > 3 * slices[2], "raiser ${slices[1]} slices, idle ${slices[2]}")
    }

    @Test
    fun `an arm whose shared clauses others use should take more of the run than one sharing nothing`() {
        val slices = IntArray(3)
        val pools = SharedPools(clauses = null, cuts = null)
        val finder = ScriptedSearch({ true }) {
            slices[0]++
            pools.contributions.note(Contribution.Clause, origin = 1, amount = 5.0)
        }
        val sharer = ScriptedSearch({ false }) { slices[1]++ }
        val idle = ScriptedSearch({ false }) { slices[2]++ }
        val workers = listOf(finder, sharer, idle).mapIndexed { arm, search ->
            trackingWorker("arm$arm", arm, search).also {
                it.sharedPools = pools
                it.sharing = setOf(Contribution.Clause)
            }
        }
        var polls = 0

        Portfolio.thompson(workers).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { ++polls > 300 })
        }

        assertTrue(slices[1] > 3 * slices[2], "sharer ${slices[1]} slices, idle ${slices[2]}")
    }

    @Test
    fun `an arm below its owed share should be scheduled before the policy chooses`() {
        val reached = ArrayList<Int>()
        val clock = TickingTimeSource()
        val fallback = clock.markNow() + 10.seconds

        endlessCountedPortfolio(reached, sliceMillis = 20L, minShares = doubleArrayOf(1.0, 0.0), clock = clock).use {
            it.minimize(ExecutionControl { reached.size >= 5 || fallback.hasPassedNow() })
        }

        assertEquals(listOf(0, 1, 0, 0, 0), reached)
    }

    @Test
    fun `bounded satisfaction should owe minimum shares by node charges`() {
        for (peerMillis in listOf(1L, 100L)) {
            val budget = NodeBudget(100)
            val clock = TestTimeSource()
            val reached = ArrayList<Int>()
            val workers = List(2) { arm ->
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = false
                    override val stats: SolveStats get() = SolveStats.EMPTY
                    override var work: Long = 0L
                        private set

                    override fun runSlice(
                        global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
                    ): SolveResult? {
                        reached += arm
                        if (arm == 0) {
                            budget.spend()
                            work += 40L
                            clock += 10.milliseconds
                        } else {
                            budget.spendMoves(8)
                            work += 8L
                            clock += peerMillis.milliseconds
                        }
                        return null
                    }
                }
                PortfolioWorker.ofSolve("worker-$arm", arm, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }
            }

            Portfolio.thompson(workers, baseSliceWork = 40L, minShares = doubleArrayOf(0.75, 0.0)).use {
                it.nodeBudget = budget
                it.runTimeSource = clock
                it.solve(ExecutionControl { reached.size >= 4 })
            }

            assertEquals(listOf(0, 0, 1, 0), reached)
        }
    }

    @Test
    fun `an overshooting slice should not wipe peer bandit history`() {
        val slices = IntArray(3)
        val reliable = object : SlicedSearch() {
            private var nextObjective = 1_000.0
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                if (slices[0]++ < 30) slice.publish(--nextObjective)
                work += 5_000L
                return null
            }
        }
        val idle = object : SlicedSearch() {
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                slices[1]++
                work += 5_000L
                return null
            }
        }
        val overshooting = object : SlicedSearch() {
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                slices[2]++
                if (slices[2] == 1) {
                    work += 5_000L
                    return null
                }
                work += 10_000_000L
                return MinimizeResult.Unknown(TerminationReason.BudgetExhausted)
            }
        }
        val workers = listOf(
            trackingWorker("reliable", 0, reliable).also { it.restartingSearch = true },
            trackingWorker("idle", 1, idle).also { it.restartingSearch = true },
            trackingWorker("overshooting", 2, overshooting).also { it.restartingSearch = true },
        )

        Portfolio.thompson(workers, seed = 7L, baseSliceWork = 5_000L, maxSliceWork = 5_000L, sliceGrowth = 1.0,
            reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 140 })
        }

        assertTrue(slices[0] > 3 * slices[1], "reliable=${slices[0]}, idle=${slices[1]}, overshoot=${slices[2]}")
    }

    @Test
    fun `an overshooting slice should not bury the arm under massive failure mass`() {
        val slices = IntArray(2)
        val idle = object : SlicedSearch() {
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                if (slices[0]++ == 0) slice.publish(1_000.0)
                work += 5_000L
                return null
            }
        }
        val recovering = object : SlicedSearch() {
            private var nextObjective = 500.0
            override var work: Long = 0L
                private set
            override fun advance(slice: Slice): MinimizeResult? {
                val index = ++slices[1]
                if (index >= 3) slice.publish(--nextObjective)
                work += if (index == 2) 10_000_000L else 5_000L
                return null
            }
        }
        val workers = listOf(
            trackingWorker("idle", 0, idle).also { it.restartingSearch = true },
            trackingWorker("recovering", 1, recovering).also { it.restartingSearch = true },
        )

        Portfolio.thompson(workers, seed = 11L, baseSliceWork = 5_000L, maxSliceWork = 5_000L, sliceGrowth = 1.0,
            reseedStaleThreshold = 0).also { it.runTimeSource = TestTimeSource() }.use {
            it.minimize(ExecutionControl { slices.sum() >= 50 })
        }

        assertTrue(slices[1] > slices[0], "recovering=${slices[1]}, idle=${slices[0]}")
    }

    @Test
    fun `declined lp default arm should retire in satisfaction and leave remaining turns to complete peer`() {
        val slices = IntArray(2)
        val declinedLp = LpStatsSink().also {
            it.observeComponentAdmission("FUNDING", 0, 0L)
            it.observeNodePass()
        }.snapshot()
        val lpHandle = object : ResumableSolve {
            override val isDone: Boolean get() = false
            override val stats: SolveStats get() = SolveStats(lp = declinedLp)
            override var work: Long = 0L
                private set
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                slices[0]++
                work += 10L
                return null
            }
        }
        val cpHandle = object : ResumableSolve {
            override val isDone: Boolean get() = false
            override val stats: SolveStats get() = SolveStats.EMPTY
            override var work: Long = 0L
                private set
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                slices[1]++
                work += 10L
                return null
            }
        }
        val workers = listOf(
            PortfolioWorker.ofSolve("bt/lp-default", 0, resumable = { lpHandle }) { _, _ ->
                error("the retained handle must run")
            }.also { it.backtrackArm = BacktrackArm.LpDefault },
            PortfolioWorker.ofSolve("bt/satOptimized", 1, resumable = { cpHandle }) { _, _ ->
                error("the retained handle must run")
            }.also { it.backtrackArm = BacktrackArm.SatOptimized },
        )

        Portfolio.thompson(workers, seed = 3L, baseSliceWork = 10L, maxSliceWork = 10L, sliceGrowth = 1.0)
            .also { it.runTimeSource = TestTimeSource() }.use {
                it.solve(ExecutionControl { slices.sum() >= 10 })
            }

        assertEquals(1, slices[0])
        assertEquals(9, slices[1])
    }
}
