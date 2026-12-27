package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.IncumbentBootstrapSearch
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.Optimizer
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.engine.RepairSearchStep
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.meta.alns.AlnsTestFixtures.NoFeasibleLs
import com.eignex.klause.meta.alns.AlnsTestFixtures.SELECT_DEAREST
import com.eignex.klause.meta.alns.AlnsTestFixtures.SELECT_WEIGHTS
import com.eignex.klause.meta.alns.AlnsTestFixtures.bootstrapAt
import com.eignex.klause.meta.alns.AlnsTestFixtures.opening
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectObjective
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectOptimum
import com.eignex.klause.meta.alns.AlnsTestFixtures.selectProblem
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.InstructionOnlySearch
import com.eignex.klause.portfolio.Portfolio
import com.eignex.klause.portfolio.PortfolioDiagnostics
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.Slice
import com.eignex.klause.portfolio.SlicedSearch
import com.eignex.klause.portfolio.TrackingResumableSearch
import com.eignex.klause.portfolio.fixedBandit
import com.eignex.klause.portfolio.trackingWorker
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class AlnsResumableTest {
    @Test
    fun `paid CP bootstrap should yield to the next worker and resume`() {
        val problem = selectProblem()
        val clock = TestTimeSource()
        val offer = 6L
        var opened = 0
        var bootstrapNodes = 0L
        val backtrack = object : ResumableOptimizer<BacktrackParams>,
            Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                opened++
                return object : SlicedSearch() {
                    override val stats: SolveStats
                        get() = SolveStats(search = SearchStats(nodes = SumResult(bootstrapNodes.toDouble())))

                    override fun advance(slice: Slice): MinimizeResult? {
                        val start = bootstrapNodes
                        while (!slice.global() && (slice.work < 0L || bootstrapNodes - start < slice.work)) {
                            bootstrapNodes++
                            clock += 1.milliseconds
                        }
                        return null
                    }
                }
            }
        }
        val alns = Alns(inner = NoFeasibleLs(problem), backtrack = backtrack)
        val lns = PortfolioWorker.of("alns", 0, alns.session(), LocalSearchParams(randomSeed = 0L), selectObjective,
            withInstructionBudget = { params, limit -> params.copy(maxInstructions = limit) },
        ).also { it.family = ArmFamily.Lns }
        var nodesAtSibling: Long? = null
        val siblingSearch = object : ResumableSearch by TrackingResumableSearch(
            null, onRun = { if (nodesAtSibling == null) nodesAtSibling = bootstrapNodes },
        ) {
            override val stats = SolveStats(ls = LocalSearchStats(moves = SumResult(1.0)))
        }
        val sibling = trackingWorker("sibling", 1, siblingSearch).also { it.family = ArmFamily.LocalSearch }
        val charges = mutableListOf<Long>()
        val diagnostics = PortfolioDiagnostics(3 * offer) { event ->
            if (event is PortfolioEvent.Charged) charges += event.charge
        }

        Portfolio(listOf(lns, sibling), fixedBandit(2, 1), baseSliceWork = offer, maxSliceWork = offer,
            diagnostics = diagnostics,
        ).apply { runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 20.milliseconds))
        }

        assertEquals(offer, nodesAtSibling)
        assertEquals(2 * offer, bootstrapNodes)
        assertEquals(1, opened)
        assertEquals(listOf(offer, offer, offer), charges)
    }

    @Test
    fun `complete bootstrap should resume one search until its first incumbent`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        var opened = 0
        val search = object : SlicedSearch() {
            override val stats: SolveStats
                get() = SolveStats(search = SearchStats(nodes = SumResult(sliceCount * 13.0)))

            override fun advance(slice: Slice): MinimizeResult? {
                assertEquals(40L, slice.work)
                if (sliceCount == 1) return null
                return selectFound(sample, stats).also(slice.onIncumbent)
            }
        }
        val backtrack = object :
            ResumableOptimizer<BacktrackParams>,
            Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams) = error("cold bootstrap")
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                opened++
                return search
            }
        }
        val alns = Alns(inner = NoFeasibleLs(problem), backtrack = backtrack, maxIterations = 0)
        val callbacks = mutableListOf<Sample>()
        val handle = assertIs<InstructionSlicedSearch>(alns.resumable(selectObjective,
            LocalSearchParams(randomSeed = 0L)))

        assertNull(
            handle.runScheduledSlice(ExecutionControl.Never, Long.MAX_VALUE, 50, 40, 1.25) { callbacks += it.sample },
        )
        val result = assertNotNull(
            handle.runScheduledSlice(ExecutionControl.Never, Long.MAX_VALUE, 50, 40, 1.25) { callbacks += it.sample },
        )
        handle.close()

        assertSame(sample, result.assignment)
        assertEquals(listOf(sample), callbacks)
        assertEquals(1, opened)
        assertEquals(1, search.closes)
        assertEquals(26L, result.stats.alns.bootstrapCpNodes)
    }

    @Test
    fun `terminal CP bootstrap should close before local bootstrap`() {
        val problem = selectProblem()
        val terminal = MinimizeResult.Unknown(TerminationReason.BudgetExhausted, SolveStats.EMPTY)
        var cpClosedAtLocalStart = false
        val cp = TrackingResumableSearch(terminal)
        val backtrack = BacktrackSolver(problem).opening(cp)
        val inner = object : Optimizer<LocalSearchParams> by NoFeasibleLs(problem) {
            override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult {
                cpClosedAtLocalStart = cp.closes > 0
                return terminal
            }
        }
        val handle = Alns(inner = inner, backtrack = backtrack).resumable(selectObjective,
            LocalSearchParams(randomSeed = 0L))

        handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {}

        assertTrue(cpClosedAtLocalStart)
    }

    @Test
    fun `local bootstrap should retain its walk across instruction slices`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        var opened = 0
        val search = object : InstructionOnlySearch() {
            override val stats: SolveStats
                get() = SolveStats(ls = LocalSearchStats(moves = SumResult(sliceCount * 7.0)))

            override fun advance(slice: Slice): MinimizeResult? {
                if (sliceCount == 1) return null
                return selectFound(sample, stats).also(slice.onIncumbent)
            }
        }
        val inner = object :
            ResumableOptimizer<LocalSearchParams>,
            Optimizer<LocalSearchParams> by NoFeasibleLs(problem) {
            override fun minimize(objective: Objective, params: LocalSearchParams) = error("cold bootstrap")
            override fun resumable(objective: Objective, params: LocalSearchParams): ResumableSearch {
                opened++
                return search
            }
        }
        val alns = Alns(inner = inner, maxIterations = 0)
        val handle = assertIs<InstructionSlicedSearch>(alns.resumable(selectObjective,
            LocalSearchParams(randomSeed = 0L)))
        val bootstrap = assertIs<IncumbentBootstrapSearch>(handle)

        assertNull(handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})
        assertTrue(bootstrap.bootstrapPending)
        val result = assertNotNull(handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})

        assertFalse(bootstrap.bootstrapPending)
        assertSame(sample, result.assignment)
        assertEquals(1, opened)
        assertEquals(1, search.closes)
        assertEquals(14L, handle.stats.alns.bootstrapLsMoves)
    }

    @Test
    fun `neighborhood slices should retain the accepted incumbent`() {
        val problem = selectProblem()
        val initial = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        var bootstraps = 0
        val incumbents = mutableListOf<Sample>()
        val repairs = mutableListOf<Sample>()
        val inner = object : Optimizer<LocalSearchParams> by NoFeasibleLs(problem) {
            override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult {
                bootstraps++
                return MinimizeResult.BestFound(initial, objective.evaluate(initial), TerminationReason.BudgetExhausted)
            }
        }
        val alns = Alns(
            inner = inner,
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator { context ->
                    incumbents += context.incumbent
                    Sample(
                        context.incumbent.bools.copyOf().also { it[SELECT_DEAREST[repairs.size]] = false },
                        LongArray(0),
                    ).also(repairs::add)
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 3,
            flipsPerIteration = 50,
        )
        val callbacks = mutableListOf<Sample>()
        val handle = assertIs<InstructionSlicedSearch>(alns.resumable(selectObjective,
            LocalSearchParams(randomSeed = 0L)))

        repeat(2) {
            assertNull(handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE,
                50) { callbacks += it.sample })
        }
        val result = assertNotNull(
            handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) { callbacks += it.sample },
        )

        assertEquals(listOf(initial) + repairs.take(2), incumbents)
        assertEquals(listOf(initial) + repairs, callbacks)
        assertSame(repairs.last(), result.assignment)
        assertEquals(1, bootstraps)
    }

    @Test
    fun `retained CP repairs should replace an expired slice token`() {
        val problem = selectProblem()
        var expired = false
        val handles = mutableListOf<RepairSearch>()
        val alns = Alns(
            inner = NoFeasibleLs(problem),
            backtrack = BacktrackSolver(problem),
            backtrackParams = BacktrackParams(randomSeed = 0L),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator { context ->
                    val repair = assertNotNull(context.repairSearch)
                    handles += repair
                    assertNotNull(
                        repair.repair(Assumptions.None, 100, Double.POSITIVE_INFINITY, context.params.cancellation),
                    )
                    expired = true
                    context.incumbent
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 2,
            flipsPerIteration = 50,
        )
        val handle = assertIs<InstructionSlicedSearch>(alns.resumable(LinearObjective(),
            LocalSearchParams(randomSeed = 0L)))

        assertNull(handle.runInstructionSlice(ExecutionControl { expired }, Long.MAX_VALUE, 50) {})
        assertNotNull(handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})

        assertEquals(2, handles.size)
        assertSame(handles[0], handles[1])
    }

    @Test
    fun `CP bootstrap and destroyed neighborhoods should respect caller pins`() {
        val problem = selectProblem()
        val pins = Assumptions(bools = SELECT_DEAREST.associateWith { true })
        for (resumable in listOf(false, true)) {
            var repairs = 0
            val alns = Alns(
                inner = NoFeasibleLs(problem),
                backtrack = BacktrackSolver(problem),
                backtrackParams = BacktrackParams(randomSeed = 0L),
                destroyOperators = listOf(DestroyOperator.Random),
                repairOperators = listOf(
                    RepairOperator { context ->
                        repairs++
                        assertTrue(SELECT_DEAREST.all { context.incumbent.bools[it] })
                        assertTrue(SELECT_DEAREST.none { it in context.freed.bools })
                        assertTrue(SELECT_DEAREST.all { context.pinAssumptions.boolValueOrNull(it) == true })
                        context.incumbent
                    },
                ),
                minDestroyFraction = 1.0,
                maxDestroyFraction = 1.0,
                maxIterations = 1,
            )
            val params = LocalSearchParams(randomSeed = 0L, assumptions = pins)

            val result = if (resumable) {
                alns.resumable(selectObjective, params).use {
                    assertNotNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {})
                }
            } else {
                alns.minimize(selectObjective, params)
            }

            assertTrue(SELECT_DEAREST.all { assertNotNull(result.assignment).bools[it] })
            assertEquals(1, repairs)
        }
    }

    @Test
    fun `a bootstrap callback failure should close the child and release the ALNS handle`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val incumbent =
            MinimizeResult.BestFound(sample, selectObjective.evaluate(sample), TerminationReason.BudgetExhausted)
        val child = TrackingResumableSearch(null, incumbent, closeFailure = "child close")
        val alns = Alns(inner = NoFeasibleLs(problem).opening(child))
        val handle = alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L))

        val failure = assertFailsWith<IllegalArgumentException> {
            handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE) { throw IllegalArgumentException("callback") }
        }
        handle.close()
        alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L)).close()

        assertEquals("callback", failure.message)
        assertEquals("child close", failure.suppressedExceptions.single().message)
        assertEquals(1, child.closes)
    }

    @Test
    fun `closing a paused bootstrap should release both searches when one close fails`() {
        val problem = selectProblem()
        val cp = TrackingResumableSearch(null, closeFailure = "CP close")
        val ls = TrackingResumableSearch(null)
        val backtrack = BacktrackSolver(problem).opening(cp)
        val inner = NoFeasibleLs(problem).opening(ls)
        val alns = Alns(inner = inner, backtrack = backtrack)
        val handle = alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L))

        assertNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})
        val failure = assertFailsWith<IllegalStateException> { handle.close() }
        handle.close()
        alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L)).close()

        assertEquals("CP close", failure.message)
        assertEquals(1, cp.closes)
        assertEquals(1, ls.closes)
    }

    @Test
    fun `seeded ordinary repairs should retain a reproducible random stream`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val seeds = List(2) { mutableListOf<Long?>() }
        repeat(2) { attempt ->
            val alns = Alns(
                inner = bootstrapAt(problem, sample),
                destroyOperators = listOf(DestroyOperator.Random),
                repairOperators = listOf(
                    RepairOperator { context ->
                        seeds[attempt] += context.params.randomSeed
                        context.incumbent
                    },
                ),
                minDestroyFraction = 1.0,
                maxDestroyFraction = 1.0,
                maxIterations = 3,
                flipsPerIteration = 1,
                rng = Random(3),
            )
            alns.minimize(selectObjective, LocalSearchParams(randomSeed = 3L, maxInstructions = 3))
        }

        assertEquals(3, seeds[0].filterNotNull().distinct().size)
        assertEquals(seeds[0], seeds[1])
    }

    @Test
    fun `the outer instruction cap should span retained neighborhood slices`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val allowances = mutableListOf<Long>()
        val alns = Alns(
            inner = bootstrapAt(problem, sample),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator { context ->
                    allowances += context.params.maxFlips
                    context.incumbent
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 8,
            flipsPerIteration = 50,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, maxInstructions = 120)),
        )

        repeat(2) { assertNull(handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {}) }
        val result = assertNotNull(handle.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})

        assertEquals(listOf(50L, 50L, 20L), allowances)
        assertEquals(120L, result.stats.alns.outerAllowance)
    }

    @Test
    fun `failed bootstrap should report both engines without charging an outer repair`() {
        val problem = selectProblem()
        val backtrack = object : Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams) = MinimizeResult.Unknown(
                TerminationReason.BudgetExhausted,
                SolveStats(search = SearchStats(nodes = SumResult(13.0))),
            )
        }
        val inner = object : Optimizer<LocalSearchParams> by NoFeasibleLs(problem) {
            override fun minimize(objective: Objective, params: LocalSearchParams) = MinimizeResult.Unknown(
                TerminationReason.BudgetExhausted,
                SolveStats(ls = LocalSearchStats(moves = SumResult(7.0))),
            )
        }

        val result = Alns(inner = inner, backtrack = backtrack).minimize(
            selectObjective,
            LocalSearchParams(randomSeed = 0L, maxInstructions = 120),
        )

        assertIs<MinimizeResult.Unknown>(result)
        assertEquals(13L, result.stats.alns.bootstrapCpNodes)
        assertEquals(7L, result.stats.alns.bootstrapLsMoves)
        assertEquals(0L, result.stats.alns.outerAllowance)
        assertEquals(0L, result.stats.alns.repairCpNodes)
        assertEquals(0L, result.stats.alns.repairLsMoves)
        assertEquals(7.0, result.stats.ls.moves.sum)
    }

    @Test
    fun `inner repair counters should remain distinct from clipped outer allowances`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        var calls = 0
        val inner = object : Optimizer<LocalSearchParams> by LocalSearchSolver(problem) {
            override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult {
                calls++
                return MinimizeResult.BestFound(
                    sample,
                    objective.evaluate(sample),
                    TerminationReason.BudgetExhausted,
                    SolveStats(ls = LocalSearchStats(moves = SumResult(7.0))),
                )
            }
        }
        val alns = Alns(
            inner = inner,
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(InnerLsRepair()),
            minDestroyFraction = 0.5,
            maxDestroyFraction = 0.5,
            maxIterations = 8,
            flipsPerIteration = 50,
        )

        val result = alns.minimize(selectObjective, LocalSearchParams(randomSeed = 0L, maxInstructions = 120))

        assertEquals(4, calls)
        assertSame(sample, result.assignment)
        assertEquals(7L, result.stats.alns.bootstrapLsMoves)
        assertEquals(21L, result.stats.alns.repairLsMoves)
        assertEquals(120L, result.stats.alns.outerAllowance)
        assertEquals(0.0, result.stats.ls.moves.sum)
    }

    @Test
    fun `retained complete repair counters should count each fragment once`() {
        val problem = selectProblem()
        val incumbent = selectOptimum()
        var cumulativeNodes = 13L
        var recordedNodes = 0L
        val retained = object : RepairSearch {
            override val stats: SolveStats
                get() = SolveStats(search = SearchStats(nodes = SumResult(cumulativeNodes.toDouble())))
            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                cumulativeNodes += 5
            }
            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long) =
                RepairSearchStep(incumbent, TerminationReason.SearchExhausted)
        }
        val context = RepairContext(
            inner = NoFeasibleLs(problem),
            params = LocalSearchParams(randomSeed = 0L),
            objective = selectObjective,
            pinAssumptions = Assumptions.None,
            incumbent = incumbent,
            freed = FreedVars(intArrayOf(0), IntArray(0)),
            repairSearch = retained,
            recordInnerWork = { nodes, moves ->
                recordedNodes += nodes
                assertEquals(0L, moves)
            },
        )

        repeat(2) { assertSame(incumbent, BacktrackRepair().repair(context)) }

        assertEquals(10L, recordedNodes)
        assertEquals(23L, cumulativeNodes)
    }

    @Test
    fun `retained repair observations should keep scoped closure separate from a completion`() {
        val problem = selectProblem()
        val incumbent = selectOptimum()
        for (sample in listOf(null, incumbent)) {
            var observed: MinimizeResult? = null
            val retained = object : RepairSearch {
                override fun begin(assumptions: Assumptions, decisionBudget: Long, cutoff: Double,
                    cancellation: ExecutionControl) = Unit
                override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long) =
                    RepairSearchStep(sample, TerminationReason.SearchExhausted)
            }
            val context = RepairContext(NoFeasibleLs(problem), LocalSearchParams(randomSeed = 0L), selectObjective,
                Assumptions.None, incumbent, FreedVars(intArrayOf(0), IntArray(0)), repairSearch = retained,
                recordRepairResult = { observed = it })

            val repaired = BacktrackRepair().repair(context)

            assertSame(sample, repaired)
            if (sample == null) {
                assertEquals(TerminationReason.SearchExhausted, assertIs<MinimizeResult.Unknown>(observed).reason)
            } else {
                assertEquals(TerminationReason.SearchExhausted, assertIs<MinimizeResult.BestFound>(observed).reason)
            }
        }
    }

    @Test
    fun `retained repairs should spend one outer solve allowance across slices`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val budget = NodeBudget(100L)
        val alns = Alns(
            inner = bootstrapAt(problem, sample),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(RepairOperator { it.incumbent }),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 8,
            flipsPerIteration = 50,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, nodeBudget = budget)),
        )

        val result = handle.use {
            assertNull(it.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})
            assertNotNull(it.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 50) {})
        }

        assertEquals(80L, result.stats.alns.outerAllowance)
        assertEquals(100L, budget.spent)
    }

    @Test
    fun `default ALNS should not retire after 50 iterations while budget remains`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        var repairs = 0
        val alns = Alns(
            inner = bootstrapAt(problem, sample),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator {
                    repairs++
                    it.incumbent
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 1L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L)),
        )

        handle.use {
            assertNull(it.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 65L) {})
            assertFalse(it.isDone)
        }
        assertEquals(65, repairs)
    }

    @Test
    fun `wall clock CP bootstrap should yield on bounded sliceWork and resume to an incumbent`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        var calls = 0
        val search = object : SlicedSearch() {
            override var work: Long = 0L
                private set

            override fun advance(slice: Slice): MinimizeResult? {
                calls++
                if (slice.work < 0L) return selectFound(sample, SolveStats.EMPTY)
                work += slice.work
                return if (calls == 1) null else selectFound(sample, SolveStats.EMPTY)
            }
        }
        val backtrack = BacktrackSolver(problem).opening(search)
        val alns = Alns(
            inner = NoFeasibleLs(problem),
            backtrack = backtrack,
            maxIterations = 0,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L)),
        )
        val incumbents = mutableListOf<Sample>()

        handle.use {
            assertNull(it.runScheduledSlice(ExecutionControl.Never, 1_000L, 100L, 125L, 0.8) { found ->
                incumbents += found.sample
            })
            assertTrue(incumbents.isEmpty())
            val terminal = assertNotNull(
                it.runScheduledSlice(ExecutionControl.Never, 1_000L, 100L, 125L, 0.8) { found ->
                    incumbents += found.sample
                },
            )
            assertEquals(sample, terminal.assignment)
            assertEquals(listOf(sample), incumbents)
        }
    }

    @Test
    fun `CP repair should clip maxDecisions and budget subsequent repairs by actual CP work`() {
        val problem = selectProblem()
        val sample = selectOptimum()
        val retainedLimits = mutableListOf<Long>()
        var cumulativeNodes = 0L
        val retained = object : RepairSearch {
            override val stats: SolveStats
                get() = SolveStats(search = SearchStats(nodes = SumResult(cumulativeNodes.toDouble())))

            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                retainedLimits += decisionBudget
                cumulativeNodes += minOf(decisionBudget, 400L)
            }

            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long) =
                RepairSearchStep(sample, TerminationReason.BudgetExhausted)
        }
        val context = RepairContext(
            inner = NoFeasibleLs(problem),
            params = LocalSearchParams(randomSeed = 0L),
            objective = selectObjective,
            pinAssumptions = Assumptions.None,
            incumbent = sample,
            freed = FreedVars(intArrayOf(0), IntArray(0)),
            repairSearch = retained,
            maxRepairDecisions = 500L,
        )
        assertEquals(sample, BacktrackRepair(label = "deep", maxDecisions = 10_000L).repair(context))
        assertTrue(retainedLimits.single() <= 500L)

        val repairLimits = mutableListOf<Long>()
        val stubBacktrack = object : Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult {
                repairLimits += params.maxDecisions
                return MinimizeResult.BestFound(
                    sample,
                    objective.evaluate(sample),
                    TerminationReason.BudgetExhausted,
                    SolveStats(search = SearchStats(nodes = SumResult(600.0))),
                )
            }
        }
        val calibrated = Alns(
            inner = bootstrapAt(problem, sample),
            backtrack = stubBacktrack,
            backtrackParams = BacktrackParams(randomSeed = 0L),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(BacktrackRepair(label = "deep", maxDecisions = 10_000L)),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 1_000L,
        )
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        val handle = assertIs<InstructionSlicedSearch>(
            calibrated.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal)),
        )
        val incumbents = mutableListOf<Sample>()
        handle.use {
            assertNull(it.runScheduledSlice(ExecutionControl.Never, Long.MAX_VALUE, 800L, 1_000L, 0.8) { found ->
                incumbents += found.sample
            })
            assertTrue(repairLimits.size >= 2)
            assertTrue(repairLimits.all { limit -> limit <= 1_000L })
            assertTrue(repairLimits.last() < repairLimits.first())
            assertEquals(listOf(suboptimal, sample), incumbents)
        }
    }

    @Test
    fun `zero node cp repairs should account for propagation work within the slice allowance`() {
        val problem = selectProblem()
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        var cpCalls = 0
        val stubBacktrack = object : Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult {
                cpCalls++
                return MinimizeResult.Unknown(
                    TerminationReason.BudgetExhausted,
                    SolveStats(search = SearchStats(propagationWork = SumResult(2_000_000.0))),
                )
            }
        }
        val alns = Alns(
            inner = bootstrapAt(problem, suboptimal),
            backtrack = stubBacktrack,
            backtrackParams = BacktrackParams(randomSeed = 0L),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(BacktrackRepair(label = "deep", maxDecisions = 10_000L)),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 1_000L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal)),
        )
        handle.use {
            assertNull(it.runScheduledSlice(ExecutionControl.Never, Long.MAX_VALUE, 800L, 1_000L, 0.8) {})
            assertTrue(cpCalls in 1..4, "expected propagation-heavy 0-node repairs to exhaust slice promptly: $cpCalls")
        }
    }

    @Test
    fun `time bounded slice cancelled early should not bill full offered instructions`() {
        val problem = selectProblem()
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        var repairs = 0
        val alns = Alns(
            inner = bootstrapAt(problem, suboptimal),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(
                RepairOperator {
                    repairs++
                    null
                },
            ),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 10L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(selectObjective, LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal)),
        )
        handle.use {
            assertNull(
                it.runScheduledSlice(
                    ExecutionControl { repairs >= 1 },
                    sliceMillis = 60_000L,
                    sliceInstructions = 120_000L,
                    sliceWork = 150_000L,
                    instructionsPerWork = 0.8,
                ) {},
            )
            assertEquals(1, repairs)
            assertTrue(it.work < 150_000L, "early-cancelled wall-clock slice should not bill full offer: ${it.work}")
        }
    }

    @Test
    fun `reproducible backtrack repair should poll remaining work during begin and slice`() {
        val problem = selectProblem()
        val incumbent = selectOptimum()
        val safetyCap = 100
        var currentWork = 100L
        var observedSliceWork = -1L
        var sliceSteps = 0
        var recordedCpWork = 0L
        var recordedResult: MinimizeResult? = null
        val retained = object : RepairSearch {
            override val work: Long get() = currentWork

            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                currentWork += 10L
                assertFalse(cancellation())
            }

            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long): RepairSearchStep {
                observedSliceWork = work
                while (!cancellation() && sliceSteps < safetyCap) {
                    sliceSteps++
                    currentWork += 10L
                }
                return RepairSearchStep(incumbent, null)
            }
        }
        val context = RepairContext(
            inner = NoFeasibleLs(problem),
            params = LocalSearchParams(randomSeed = 0L, cancellation = ExecutionControl.workScheduled()),
            objective = selectObjective,
            pinAssumptions = Assumptions.None,
            incumbent = incumbent,
            freed = FreedVars(intArrayOf(0), IntArray(0)),
            repairSearch = retained,
            recordInnerCpWork = { recordedCpWork += it },
            recordRepairResult = { recordedResult = it },
            maxRepairDecisions = 40L,
        )

        val repaired = BacktrackRepair(label = "deep", maxDecisions = 10_000L).repair(context)

        assertSame(incumbent, repaired)
        assertTrue(observedSliceWork in 1L..40L, "expected bounded repair slice allowance: $observedSliceWork")
        assertTrue(sliceSteps in 1 until safetyCap, "expected repair slice to stop when allowance ran out: $sliceSteps")
        assertTrue(recordedCpWork >= 40L, "expected completed repair work to be preserved: $recordedCpWork")
        assertEquals(TerminationReason.BudgetExhausted, assertIs<MinimizeResult.BestFound>(recordedResult).reason)

        var beginSteps = 0
        var runSliceCalls = 0
        var beginWork = 0L
        var beginRecorded = 0L
        val heavyRebind = object : RepairSearch {
            override val work: Long get() = beginWork

            override fun begin(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) {
                while (!cancellation() && beginSteps < safetyCap) {
                    beginSteps++
                    beginWork += 15L
                }
            }

            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long): RepairSearchStep {
                runSliceCalls++
                return RepairSearchStep(null, TerminationReason.SearchExhausted)
            }
        }
        val rebindResult = BacktrackRepair(label = "deep", maxDecisions = 10_000L).repair(
            context.copy(
                repairSearch = heavyRebind,
                recordInnerCpWork = { beginRecorded += it },
                recordRepairResult = null,
            ),
        )

        assertNull(rebindResult)
        assertTrue(beginSteps in 1 until safetyCap, "expected rebind to stop when allowance ran out: $beginSteps")
        assertEquals(0, runSliceCalls)
        assertTrue(beginRecorded >= 40L, "expected completed rebind work to be preserved: $beginRecorded")
    }

    @Test
    fun `reproducible ALNS should bound zero decision CP repair work and preserve completed charges`() {
        val problem = selectProblem()
        val suboptimal = Sample(BooleanArray(SELECT_WEIGHTS.size) { true }, LongArray(0))
        val budget = NodeBudget(100L)
        val safetyCap = 100
        var calls = 0
        var secondCallSteps = 0
        val stubBacktrack = object : ResumableOptimizer<BacktrackParams>,
            Optimizer<BacktrackParams> by BacktrackSolver(problem) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                calls++
                return object : SlicedSearch() {
                    override var work: Long = 0L
                        private set

                    override fun advance(slice: Slice): MinimizeResult? {
                        // First call completes one atomic step larger than the 50-unit slice.
                        if (calls == 1) {
                            work += 70L
                            return null
                        }
                        while (!slice.global() && (slice.work < 0L || work < slice.work) &&
                            secondCallSteps < safetyCap
                        ) {
                            secondCallSteps++
                            work += 10L
                        }
                        return null
                    }
                }
            }
        }
        val alns = Alns(
            inner = bootstrapAt(problem, suboptimal),
            backtrack = stubBacktrack,
            backtrackParams = BacktrackParams(randomSeed = 0L, nodeBudget = budget),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(BacktrackRepair(label = "deep", maxDecisions = 10_000L)),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            flipsPerIteration = 1_000L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(
                selectObjective,
                LocalSearchParams(randomSeed = 0L, initialAssignment = suboptimal, nodeBudget = budget),
            ),
        )

        handle.use {
            assertNull(
                it.runScheduledSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 40L, 50L, 0.8) {},
            )
            assertFalse(budget.exhausted())
            assertTrue(budget.spent >= 70L, "expected atomic repair work charge to be preserved: ${budget.spent}")

            val done = assertNotNull(
                it.runScheduledSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 40L, 50L, 0.8) {},
            )
            assertEquals(suboptimal, done.assignment)
            assertTrue(budget.exhausted())
            assertTrue(secondCallSteps in 1 until safetyCap, "expected bounded repair termination: $secondCallSteps")
            assertTrue(budget.spent <= 120L, "expected budget to remain bounded near limit: ${budget.spent}")
        }
    }

    @Test
    fun `reproducible ALNS with reused LP repair should bound LP query work allowance`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 5) },
            listOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2)),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 1L))
        val seed = Sample(BooleanArray(0), longArrayOf(5L, 5L))
        val queryLimits = mutableListOf<Long>()
        val budget = NodeBudget(40L)
        val solver = BacktrackSolver(problem, LpSolveContext(onQuery = { queryLimits += it.workLimit }))
        val alns = Alns(
            inner = NoFeasibleLs(problem),
            backtrack = solver,
            backtrackParams = BacktrackParams(
                randomSeed = 0L,
                lpPlan = LpPlan(bounding = true),
                nodeBudget = budget,
            ),
            destroyOperators = listOf(DestroyOperator.Random),
            repairOperators = listOf(BacktrackRepair(label = "deep", maxDecisions = 10_000L)),
            minDestroyFraction = 1.0,
            maxDestroyFraction = 1.0,
            maxIterations = 1,
            flipsPerIteration = 1_000L,
        )
        val handle = assertIs<InstructionSlicedSearch>(
            alns.resumable(
                objective,
                LocalSearchParams(randomSeed = 0L, initialAssignment = seed, nodeBudget = budget),
            ),
        )

        handle.use {
            val result = assertNotNull(
                it.runScheduledSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 24L, 30L, 0.8) {},
            )
            assertEquals(2.0, objective.evaluate(assertNotNull(result.assignment)))
            assertTrue(queryLimits.isNotEmpty(), "expected LP query during reused MIP repair")
            assertTrue(
                queryLimits.all { limit -> limit in 1L..30L * LP_WORK_PER_NODE },
                "expected LP query work limits bounded by 30-work slice allowance, got $queryLimits",
            )
            assertTrue(budget.spent <= 40L, "expected node budget to be respected: ${budget.spent}")
        }
    }

    private fun selectFound(sample: Sample, stats: SolveStats) =
        MinimizeResult.BestFound(sample, selectObjective.evaluate(sample), TerminationReason.BudgetExhausted, stats)
}
