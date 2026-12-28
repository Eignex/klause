package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PortfolioLifecycleTest {
    @Test
    fun `retiring every satisfaction arm should retain an accepted verdict through cancellation`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        for (terminal in listOf(SolveResult.Sat(sample), SolveResult.Unsat())) {
            var cancelled = false
            val closed = IntArray(2)
            val workers = listOf(SolveResult.Unknown(TerminationReason.Unsupported), terminal)
                .mapIndexed { index, verdict ->
                    val handle = object : ResumableSolve {
                        override val isDone: Boolean get() = true
                        override val stats: SolveStats get() = SolveStats.EMPTY
                        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long) = verdict
                        override fun close() {
                            closed[index]++
                            if (index == 1) cancelled = true
                        }
                    }
                    PortfolioWorker.ofSolve("worker-$index", index, resumable = { handle }) { _, _ ->
                        error("the retained handle must run")
                    }
                }

            val result = Portfolio.thompson(workers).use { it.solve(ExecutionControl { cancelled }) }

            assertEquals(terminal::class, result::class)
            if (result is SolveResult.Sat) assertEquals(sample, result.assignment)
            assertEquals(listOf(1, 1), closed.toList())
            assertTrue(cancelled)
        }
    }

    @Test
    fun `retiring every optimization arm should retain an accepted terminal through cancellation`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        val terminals = listOf(
            MinimizeResult.Optimal(sample, 0.0),
            MinimizeResult.Infeasible(),
            MinimizeResult.Unbounded(sample, 0.0, emptyList()),
        )
        for (terminal in terminals) {
            var cancelled = false
            val declined = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.Unsupported))
            val completed = TrackingResumableSearch(terminal)
            val handle = object : ResumableSearch by completed {
                override fun close() {
                    completed.close()
                    cancelled = true
                }
            }
            val workers = listOf(trackingWorker("declined", 0, declined), trackingWorker("completed", 1, handle))

            val result = Portfolio.thompson(workers).use { it.minimize(ExecutionControl { cancelled }) }

            assertEquals(terminal::class, result::class)
            assertEquals(terminal.assignment, result.assignment)
            assertEquals(1, declined.closes)
            assertEquals(1, completed.closes)
            assertTrue(cancelled)
        }
    }

    @Test
    fun `retired satisfaction arms should preserve a declined reason`() {
        for (reason in listOf(TerminationReason.Unsupported, TerminationReason.RepresentationDeclined)) {
            val workers = listOf(TerminationReason.BudgetExhausted, reason).mapIndexed { index, stop ->
                val handle = object : ResumableSolve {
                    override val isDone: Boolean get() = true
                    override val stats: SolveStats get() = SolveStats.EMPTY
                    override val work: Long get() = 0L
                    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long) =
                        SolveResult.Unknown(stop)
                    override fun close() = Unit
                }
                PortfolioWorker.ofSolve("worker-$index", index, resumable = { handle }) { _, _ ->
                    error("the retained handle must run")
                }
            }

            val result = Portfolio.thompson(workers).use { it.solve() }

            assertEquals(reason, assertIs<SolveResult.Unknown>(result).reason)
        }
    }

    @Test
    fun `an unsettled incumbent should retain the declined arm reason`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        for (reason in listOf(TerminationReason.Unsupported, TerminationReason.RepresentationDeclined)) {
            val first = TrackingResumableSearch(
                MinimizeResult.Unknown(TerminationReason.BudgetExhausted),
                MinimizeResult.BestFound(sample, 0.0, TerminationReason.BudgetExhausted),
            )
            val second = TrackingResumableSearch(MinimizeResult.Unknown(reason))
            val workers = listOf(trackingWorker("incumbent", 0, first), trackingWorker("declined", 1, second))

            val result = Portfolio.thompson(workers).use { it.minimize() }

            val found = assertIs<MinimizeResult.BestFound>(result)
            assertEquals(reason, found.reason)
            assertEquals(sample, found.sample)
        }
    }

    @Test
    fun `a caught reseed close failure should retire the arm and retain its incumbent`() {
        var slices = 0
        val sample = Sample(BooleanArray(0), LongArray(0))
        val handle = TrackingResumableSearch(
            null,
            MinimizeResult.BestFound(sample, 0.0, TerminationReason.BudgetExhausted),
            onRun = { slices++ },
            closeFailure = "close failure",
        )
        val spending = object : ResumableSearch by handle {
            override val work: Long get() = slices.toLong()
        }

        val result = Portfolio.thompson(
            listOf(trackingWorker("failed", 7, spending).also { it.family = ArmFamily.LocalSearch }),
            reseedStaleThreshold = 1,
        ).use { it.minimize(ExecutionControl { slices >= 3 }) }

        assertEquals(sample, assertIs<MinimizeResult.BestFound>(result).sample)
        val arm = result.stats.portfolio.arms.single()
        val diagnostic = assertNotNull(arm.failure)
        assertEquals("close", diagnostic.phase)
        assertEquals("close failure", diagnostic.message)
        assertEquals(1L, arm.failures)
        assertEquals(0L, arm.reseeds)
        assertEquals(1, handle.closes)
    }

    @Test
    fun `replacement handles should earn their complete clause count`() {
        for (clauses in listOf(1.0, 3.0, 5.0)) {
            var slices = 0
            var opened = 0
            val worker = PortfolioWorker.ofMinimize("search", 0, resumable = {
                val first = ++opened == 1
                val base = ScriptedSearch({ first && it == 0 }) { slices++ }
                object : ResumableSearch by base {
                    override val stats: SolveStats get() = SolveStats(
                        search = SearchStats(glueClauses = SumResult(if (first) 3.0 else clauses)),
                    )
                }
            }) { _, _, _, _ -> error("the retained handle must resume") }
                .also { it.restartingSearch = true }

            val result = Portfolio(listOf(worker), fixedBandit(1, 0),
                baseSliceWork = 1, maxSliceWork = 1, reseedStaleThreshold = 1,
                diagnostics = PortfolioDiagnostics(10),
            ).use { it.minimize(ExecutionControl { slices >= 3 }) }

            assertEquals(2, opened)
            assertEquals(3.0 + clauses, result.stats.portfolio.arms.single().credit["Glue"], "clauses=$clauses")
        }
    }

    @Test
    fun `ordinary arm diagnostics should preserve the surviving optimization verdict`() {
        for (phase in listOf("opening", "slice", "one-shot")) {
            val failedHandle = TrackingResumableSearch(null, onRun = { error("arm failure") })
            val worker = PortfolioWorker.ofMinimize(
                "failed",
                17,
                resumable = when (phase) {
                    "opening" -> { _ -> error("arm failure") }
                    "slice" -> { _ -> failedHandle }
                    else -> null
                },
            ) { _, _, _, _ -> sequence { error("arm failure") } }
            val sample = Sample(BooleanArray(0), LongArray(0))
            val sibling = TrackingResumableSearch(MinimizeResult.Optimal(sample, 0.0))

            val result = Portfolio.thompson(listOf(worker, trackingWorker("sibling", 18, sibling))).use {
                it.minimize()
            }

            assertEquals(sample, assertIs<MinimizeResult.Optimal>(result).sample)
            val arm = result.stats.portfolio.arms.first()
            val diagnostic = assertNotNull(arm.failure)
            assertEquals(1L, arm.failures)
            assertEquals(0L, arm.faults)
            assertEquals(17, diagnostic.armId)
            assertEquals("IllegalStateException", diagnostic.type)
            assertEquals("arm failure", diagnostic.message)
            assertEquals(phase, diagnostic.phase)
            assertEquals(1L, diagnostic.segment)
            assertTrue("IllegalStateException: arm failure" in diagnostic.trace)
            assertNull(result.stats.portfolio.arms.last().failure)
        }
    }

    @Test
    fun `accepted callback failure should remain primary after retained handle cleanup`() {
        val sample = Sample(BooleanArray(0), longArrayOf(1))
        val handle = TrackingResumableSearch(
            MinimizeResult.Optimal(sample, 1.0),
            MinimizeResult.BestFound(sample, 1.0, TerminationReason.BudgetExhausted),
            closeFailure = "close failure",
        )
        val portfolio = Portfolio.thompson(listOf(trackingWorker("failing", 0, handle)))

        val failure = assertFailsWith<IllegalStateException> {
            portfolio.minimize(
                ExecutionControl.Never,
                null,
                PortfolioIncumbents.floating(),
                onAccepted = { error("accepted output failure") },
            )
        }

        assertEquals("accepted output failure", failure.message)
        assertEquals(1, handle.closes)
        assertEquals("close failure", failure.suppressedExceptions.single().message)
    }

    @Test
    fun `retired arm should not be reopened when the bandit keeps selecting it`() {
        var dirtyRuns = 0
        val dirty = TrackingResumableSearch(
            MinimizeResult.Unknown(TerminationReason.Unsupported),
            onRun = { dirtyRuns++ },
        )
        val sample = Sample(BooleanArray(0), LongArray(0))
        val active = object : SlicedSearch() {
            override fun advance(slice: Slice) = if (sliceCount == 1) null else MinimizeResult.Optimal(sample, 0.0)
        }
        val bandit = fixedBandit(2, arm = 0)
        val portfolio = Portfolio(
            listOf(trackingWorker("dirty", 0, dirty), trackingWorker("active", 1, active)),
            bandit,
        )
        var polls = 0
        assertIs<MinimizeResult.Optimal>(portfolio.minimize(ExecutionControl { ++polls > 20 }))
        assertEquals(1, dirtyRuns)
        assertEquals(2, active.sliceCount)
        assertEquals(1, dirty.closes)
        assertEquals(1, active.closes)
    }

    @Test
    fun `failed resumable arm should be closed without rescheduling`() {
        var runs = 0
        val failed = TrackingResumableSearch(
            null,
            onRun = {
                runs++
                error("run failure")
            },
        )
        var polls = 0
        val portfolio = Portfolio.thompson(listOf(trackingWorker("failed", 0, failed)))
        assertIs<MinimizeResult.Unknown>(portfolio.minimize(ExecutionControl { ++polls > 20 }))
        assertEquals(1, runs)
        assertEquals(1, failed.closes)
    }

    @Test
    fun `global cancellation should close a paused handle`() {
        var cancelled = false
        val paused = TrackingResumableSearch(null, onRun = { cancelled = true })
        val portfolio = Portfolio.thompson(listOf(trackingWorker("paused", 0, paused)))

        assertIs<MinimizeResult.Unknown>(portfolio.minimize(ExecutionControl { cancelled }))

        assertEquals(1, paused.closes)
    }

    @Test
    fun `owner failure should remain primary when handle close fails`() {
        val handle = TrackingResumableSearch(
            result = null,
            statsFailure = "stats failure",
            closeFailure = "close failure",
        )
        val portfolio = Portfolio.thompson(listOf(trackingWorker("failing", 0, handle)))

        val failure = assertFailsWith<IllegalStateException> { portfolio.minimize() }

        assertEquals("stats failure", failure.message)
        assertEquals(1, handle.closes)
    }

    @Test
    fun `handle close failure should not prevent closing remaining handles`() {
        val failing = TrackingResumableSearch(null, closeFailure = "close failure")
        val sample = Sample(BooleanArray(0), LongArray(0))
        val terminal = TrackingResumableSearch(
            result = MinimizeResult.Optimal(sample, 0.0),
            incumbent = MinimizeResult.BestFound(sample, 0.0, TerminationReason.BudgetExhausted),
        )
        val portfolio = Portfolio.thompson(
            listOf(trackingWorker("failing", 0, failing), trackingWorker("terminal", 1, terminal)),
        )

        val failure = assertFailsWith<IllegalStateException> { portfolio.minimize() }

        assertEquals("close failure", failure.message)
        assertEquals(1, failing.closes)
        assertEquals(1, terminal.closes)
    }

    @Test
    fun `a failing one-shot arm should be retired after one segment and reported`() {
        val failing = ThrowingSolver()
        val resumable = CountingResumableSolver(slicesToVerdict = 20)
        val workers = listOf(
            PortfolioWorker.of("failing", 0, failing.session(), BacktrackParams(randomSeed = 0L)),
            PortfolioWorker.of("bt", 1, resumable.session(), BacktrackParams(randomSeed = 0L)),
        )

        val r = Portfolio.thompson(workers).use { it.solve() }

        assertIs<SolveResult.Sat>(r)
        assertEquals(1, failing.solves)
        assertEquals(listOf(1L, 0L), r.stats.portfolio.arms.map { it.failures })
        val diagnostic = assertNotNull(r.stats.portfolio.arms.first().failure)
        assertEquals("solve failure", diagnostic.message)
        assertEquals("IllegalStateException", diagnostic.type)
        assertEquals("one-shot", diagnostic.phase)
        assertEquals(0, diagnostic.armId)
        assertEquals(0L, r.stats.portfolio.arms.first().faults)
        assertNull(r.stats.portfolio.arms.last().failure)
    }

    @Test
    fun `nonresumable session optimization should retain stacked assumptions`() {
        val solver = BacktrackSolver(Problem(0, 1, arrayOf(IntDomain(0L, 1L)), emptyArray()).bake())
        val session = object : StatelessSession<BacktrackParams>(solver) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch? = null
        }
        session.push(Assumptions.None.withInt(0, 1L))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val worker = PortfolioWorker.of("pinned", 0, session, BacktrackParams(randomSeed = 0L), objective)

        val result = Portfolio.thompson(listOf(worker)).use { it.minimize(ExecutionControl.Never) }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
    }

    @Test
    fun `cancelled optimization construction should retire without stopping siblings`() {
        var openings = 0
        val sibling = TrackingResumableSearch(MinimizeResult.Optimal(Sample(BooleanArray(0), LongArray(0)), 0.0))
        val solver = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(sibling) {
            override fun session() = StatelessSession(this)

            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                openings++
                assertTrue(params.cancellation.deadline() != null)
                throw SearchInitializationCancelled(SolveStats.EMPTY, 17L)
            }
        }
        val worker = PortfolioWorker.of("opening", 0, solver.session(),
            BacktrackParams(randomSeed = 0L), LinearObjective())
        val portfolio = Portfolio.thompson(listOf(worker, trackingWorker("sibling", 1, sibling)))

        val result = portfolio.use { it.minimize(ExecutionControl.Never) }

        assertIs<MinimizeResult.Optimal>(result)
        assertEquals(1, openings)
        val arm = result.stats.portfolio.arms.first()
        assertEquals(17L, arm.work)
        assertEquals(17L, arm.initializationWork)
        assertEquals(1L, arm.initializationCancelled)
        assertEquals(0L, arm.failures)
        assertEquals(1, sibling.closes)
    }

    @Test
    fun `failed satisfaction construction should leave deferred siblings eligible`() {
        var openings = 0
        val solver = object : ResumableSolver<BacktrackParams> by CountingResumableSolver(1) {
            override fun session() = StatelessSession(this)

            override fun resumableSolve(params: BacktrackParams): ResumableSolve {
                openings++
                assertTrue(params.cancellation.deadline() != null)
                error("opening failure")
            }
        }
        val sibling = CountingResumableSolver(1)
        val workers = listOf(
            PortfolioWorker.of("opening", 0, solver.session(), BacktrackParams(randomSeed = 0L)),
            PortfolioWorker.of("sibling", 1, sibling.session(),
                BacktrackParams(randomSeed = 0L)).also { it.improvementOnly = true },
        )

        val result = Portfolio.thompson(workers).use { it.solve(ExecutionControl.Never) }

        assertIs<SolveResult.Sat>(result)
        assertEquals(1, openings)
        assertEquals(1L, result.stats.portfolio.arms.first().failures)
        assertEquals(1, sibling.opened.size)
    }
}
