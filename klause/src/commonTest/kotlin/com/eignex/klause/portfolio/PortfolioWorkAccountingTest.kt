package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class PortfolioWorkAccountingTest {
    @Test
    fun `a discretionary sibling resumes after yielding to the incumbent publisher`() {
        val budget = NodeBudget(24L)
        var improved = false
        var finished = false
        val sibling = object : PausableSlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult? {
                when (sliceCount) {
                    1 -> {
                        budget.spend()
                        slice.publish(3.0)
                    }
                    2 -> budget.spend()
                    3 -> {
                        while (!slice.global() && !slice.pause.isCancelled()) budget.spend()
                        if (slice.global()) return MinimizeResult.Unknown(TerminationReason.Cancelled)
                    }
                    else -> {
                        assertTrue(improved)
                        budget.spend()
                        slice.publish(0.0)
                        finished = true
                    }
                }
                return null
            }
        }
        val publisher = object : PausableSlicedSearch() {
            override var work = 0L

            override fun advance(slice: Slice): MinimizeResult? {
                if (sliceCount == 1) {
                    budget.spend()
                    work++
                    slice.publish(2.0)
                } else {
                    repeat(7) {
                        if (slice.global()) return null
                        budget.spend()
                        work++
                    }
                    slice.publish(1.0)
                    improved = true
                }
                return null
            }
        }
        val workers = listOf(trackingWorker("sibling", 0, sibling), trackingWorker("publisher", 1, publisher)).onEach {
            it.restartingSearch = true
        }
        val result = Portfolio(workers, fixedBandit(2, arm = 0)).apply {
            runTimeSource = TestTimeSource()
            nodeBudget = budget
        }.use { it.minimize(ExecutionControl { finished || budget.exhausted() }) }

        assertEquals(0.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `a low decision publisher leaves decisions available to a productive sibling`() {
        val budget = NodeBudget(100L)
        var finished = false
        val sibling = object : PausableSlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult? {
                val objective = if (sliceCount == 1) {
                    budget.spend()
                    3.0
                } else {
                    repeat(97) {
                        if (slice.global() || slice.pause.isCancelled()) return null
                        budget.spend()
                    }
                    finished = true
                    1.0
                }
                slice.publish(objective)
                return null
            }
        }
        var publisherSlices = 0
        val publisher = ScriptedSearch(offers = { it == 0 }, start = 3.0) {
            budget.spend()
            if (++publisherSlices > 1) finished = true
        }
        val workers = listOf(trackingWorker("sibling", 0, sibling), trackingWorker("publisher", 1, publisher)).onEach {
            it.restartingSearch = true
        }
        val result = Portfolio(workers, fixedBandit(2, arm = 0)).apply {
            runTimeSource = TestTimeSource()
            nodeBudget = budget
        }.use { it.minimize(ExecutionControl { finished || budget.exhausted() }) }

        assertEquals(1.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `repaying an overrun should charge its work once across both offers`() {
        for ((offer, overrun) in listOf(7L to 3L, 1L to 1L)) {
            val charges = ArrayList<Long>()
            val handle = object : InstructionOnlySearch() {
                override var chargedInstructions = 0L
                    private set
                override var auxiliaryWork = 0L
                    private set

                override fun advance(slice: Slice): MinimizeResult? {
                    chargedInstructions += slice.work
                    auxiliaryWork = if (sliceCount == 1) overrun else 0L
                    return null
                }
            }
            val arms = listOf(
                PortfolioWorker.ofMinimize("lns", 0, countsInstructions = true, resumable = { handle }) { _, _, _, _ ->
                    error("retained search required")
                }.also { it.family = ArmFamily.Lns },
            )

            val diagnostics = PortfolioDiagnostics(100L) { event ->
                if (event is PortfolioEvent.Charged) charges += event.charge
            }
            Portfolio(arms, fixedBandit(1, arm = 0), baseSliceWork = offer, maxSliceWork = offer,
                lsInstructionsPerWork = 1.5, diagnostics = diagnostics).use {
                it.minimize(ExecutionControl { handle.sliceCount >= 2 })
            }

            assertEquals(listOf(offer + overrun, offer - overrun), charges)
        }
    }

    private fun lsArm(problem: Problem, objective: LinearObjective): PortfolioWorker = PortfolioWorker.of(
        "ls",
        0,
        LocalSearchSolver(problem.bake()).session(),
        LocalSearchParams(randomSeed = 0L),
        objective = objective,
        withInstructionBudget = { p, limit -> p.copy(maxInstructions = limit) },
    )

    @Test
    fun `plateau reseeding should rebuild observable searches at the stale threshold`() {
        for (family in listOf(ArmFamily.LocalSearch, ArmFamily.Lns)) {
            for (threshold in listOf(0, 2, 3, 4)) {
                var slices = 0
                val handle = ScriptedSearch({ it == 0 }) { slices++ }
                val worker = trackingWorker("plateau", 0, handle).also { it.family = family }

                Portfolio.thompson(listOf(worker), reseedStaleThreshold = threshold).use {
                    it.minimize(ExecutionControl { slices >= 13 })
                }

                assertEquals(if (threshold == 0) 1 else 12 / threshold, handle.closes)
            }
        }
    }

    @Test
    fun `restarting complete backtracking arms should not reseed across non improving segments`() {
        for (growth in listOf(1.0, 2.0)) {
            for (threshold in listOf(1, 3)) {
                var slices = 0
                var opens = 0
                val offers = ArrayList<Long>()
                val source = ScriptedSearch({ it == 0 || it == 9 }) { slices++ }
                val handle = object : ObservedSearch(source, onOffer = { _, sliceNodes -> offers += sliceNodes }) {
                    override val work: Long get() = slices * 5_000L
                }
                val worker = PortfolioWorker.ofMinimize("restarting", 0, resumable = {
                    opens++
                    handle
                }) { _, _, _, _ -> error("the retained handle must resume") }.also {
                    it.restartingSearch = true
                }
                val workers = listOf(worker, trackingWorker("peer", 1, TrackingResumableSearch(null)))
                val result = Portfolio(
                    workers,
                    fixedBandit(2, arm = 0),
                    baseSliceWork = 5_000L,
                    maxSliceWork = 20_000L,
                    sliceGrowth = growth,
                    reseedStaleThreshold = threshold,
                ).use {
                    it.minimize(ExecutionControl { slices >= 10 })
                }

                assertEquals(998.0, assertIs<MinimizeResult.BestFound>(result).objectiveValue)
                assertEquals(1, opens)
                assertEquals(1, source.closes)
                assertEquals(0L, result.stats.portfolio.arms[0].reseeds)
                assertEquals(if (growth == 1.0) 5_000L else 20_000L, offers.max())
            }
        }
    }

    @Test
    fun `complete cdcl backtracking arm should prove optimality without reseeding across non improving segments`() {
        val weights = longArrayOf(7, 8, 9, 10, 11, 12, 13, 14, 15, 16)
        val values = longArrayOf(10, 11, 13, 14, 16, 17, 19, 20, 22, 23)
        val lits = IntArray(weights.size) { Lit.make(it, true) }
        val problem = boolProblem(weights.size, PseudoBoolean(weights, lits, PbOp.LE, 45L)).bake()
        val objective = LinearObjective(boolWeights = LongArray(values.size) { -values[it] })
        val incumbent = Sample(BooleanArray(weights.size) { (116 ushr it) and 1 == 1 }, LongArray(0))
        val solver = BacktrackSolver(problem)
        val params = BacktrackPresets.satOptimized(randomSeed = 0L)
        for (threshold in listOf(1, DEFAULT_RESEED_STALE_THRESHOLD)) {
            var opens = 0
            var polls = 0
            val budget = NodeBudget(5_000L)
            val session = object : StatelessSession<BacktrackParams>(solver) {
                override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                    opens++
                    return solver.resumable(objective, params)
                }
            }
            val finder = trackingWorker(
                "ls",
                0,
                TrackingResumableSearch(
                    null,
                    MinimizeResult.BestFound(incumbent, -65.0, TerminationReason.BudgetExhausted),
                ),
            ).also { it.family = ArmFamily.LocalSearch }
            val prover = PortfolioWorker.of(
                "bt/satOptimized",
                1,
                session,
                params.copy(nodeBudget = budget),
                objective = objective,
                withBound = { p, supplier -> p.copy(objectiveBoundSupplier = supplier) },
            ).also { it.restartingSearch = true }

            val result = Portfolio(
                listOf(finder, prover),
                fixedBandit(2, arm = 1),
                baseSliceWork = 2L,
                maxSliceWork = 2L,
                sliceGrowth = 1.0,
                reseedStaleThreshold = threshold,
            ).apply { nodeBudget = budget }.use {
                it.minimize(ExecutionControl { opens > 2 || budget.exhausted() || ++polls > 100_000 })
            }

            val optimal = assertIs<MinimizeResult.Optimal>(result)
            assertEquals(-65.0, optimal.objective)
            assertEquals(1, opens)
            val arm = optimal.stats.portfolio.arms[1]
            assertTrue(arm.segments > threshold + 1, "expected proof across multiple non-improving segments")
            assertEquals(0L, arm.reseeds)
        }
    }

    private fun mixedWorkers(problem: Problem, objective: LinearObjective): List<PortfolioWorker> = listOf(
        lsArm(problem, objective),
        PortfolioWorker.of(
            "bt",
            1,
            BacktrackSolver(problem.bake()).session(),
            BacktrackParams(randomSeed = 1L),
            objective = objective,
            withBound = { p, supplier -> p.copy(objectiveBoundSupplier = supplier) },
        ),
    )

    @Test
    fun `mixed sequential run should bound LS work to its counted segment allowance`() {
        val problem = Problem(0, 0, emptyArray(), emptyArray())
        val objective = LinearObjective()
        val r = Portfolio.thompson(
            mixedWorkers(problem, objective),
            baseSliceWork = 7L,
        ).use { it.minimize() }

        val best = assertIs<MinimizeResult.Optimal>(r)
        assertTrue(best.stats.ls.moves.sum in 1.0..7 * LS_INSTRUCTIONS_PER_WORK)
    }

    @Test
    fun `every arm should probe at the base allowance however many run before it`() {
        val problem = boolProblem(3, Cardinality.atLeastOne(IntArray(3) { Lit.make(it, true) }))
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 1L, 1L))
        val allowances = ArrayList<Long>()
        val arms = List(3) { i ->
            val session = LocalSearchSolver(problem.bake()).session()
            PortfolioWorker.ofMinimize(
                "ls$i",
                i,
                countsInstructions = true,
            ) { _, _, token, limit ->
                allowances += requireNotNull(limit)
                session.improvements(
                    objective,
                    LocalSearchParams(randomSeed = 0L, cancellation = token, maxInstructions = limit),
                )
            }
        }

        Portfolio.thompson(arms, baseSliceWork = 7L).use {
            it.minimize(ExecutionControl { allowances.size >= arms.size })
        }

        assertEquals(List(3) { (7 * LS_INSTRUCTIONS_PER_WORK).toLong() }, allowances)
    }

    @Test
    fun `a counted arm whose probe outlasts its time cap should hand the core to the next arm`() {
        val reached = ArrayList<Int>()
        val clock = TickingTimeSource()
        val fallback = clock.markNow() + 10.seconds

        endlessCountedPortfolio(reached, sliceMillis = 60_000L, clock = clock).use {
            it.minimize(ExecutionControl { reached.size >= 2 || fallback.hasPassedNow() })
        }

        assertEquals(listOf(0, 1), reached)
    }

    @Test
    fun `a short budget should still split into segments however long the slices are`() {
        val reached = ArrayList<Int>()
        val clock = TickingTimeSource()
        val deadline = ExecutionControl.until(clock.markNow() + 200.milliseconds)

        endlessCountedPortfolio(reached, sliceMillis = 60_000L, probeMillis = 60_000L, clock = clock).use {
            it.minimize(deadline or ExecutionControl { reached.size >= 4 })
        }

        assertEquals(4, reached.size)
    }

    @Test
    fun `opening cost should reduce the offered search allowance`() {
        val clock = TestTimeSource()
        var openingDeadline: ComparableTimeMark? = null
        var requestedMillis: Long? = null
        var remainingMillis: Long? = null
        val handle = object : SlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult? {
                requestedMillis = slice.millis
                return MinimizeResult.Unknown(TerminationReason.Unsupported)
            }
        }
        val solver = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(handle) {
            override fun session() = StatelessSession(this)

            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                openingDeadline = params.cancellation.deadline()
                clock += 5.milliseconds
                remainingMillis = (-checkNotNull(openingDeadline).elapsedNow()).inWholeMilliseconds.coerceAtLeast(0L)
                return handle
            }
        }
        val workers = listOf(
            PortfolioWorker.of("opening", 0, solver.session(), BacktrackParams(randomSeed = 0L), LinearObjective()),
            trackingWorker(
                "sibling",
                1,
                TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.Unsupported)),
            ),
        )

        Portfolio.thompson(workers).apply { runTimeSource = clock }.use {
            it.minimize(ExecutionControl.until(clock.markNow() + 10.seconds))
        }

        assertEquals(1, handle.sliceCount)
        assertTrue(checkNotNull(requestedMillis) <= checkNotNull(remainingMillis) + 1L)
    }
}
