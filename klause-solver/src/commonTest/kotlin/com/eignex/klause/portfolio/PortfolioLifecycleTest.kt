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
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PortfolioLifecycleTest {
    private val emptySample = Sample(BooleanArray(0), LongArray(0))

    private fun oneShotSolveWorker(index: Int, verdict: SolveResult, onClose: () -> Unit = {}): PortfolioWorker {
        val handle = object : ResumableSolve {
            override val isDone: Boolean get() = true
            override val stats: SolveStats get() = SolveStats.EMPTY
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long) = verdict
            override fun close() = onClose()
        }
        return PortfolioWorker.ofSolve("worker-$index", index, resumable = { handle }) { _, _ ->
            error("resumable required")
        }
    }

    @Test
    fun `retiring every arm should retain accepted solve terminals through cancellation`() {
        for (terminal in listOf(SolveResult.Sat(emptySample), SolveResult.Unsat())) {
            var cancelled = false
            val closed = IntArray(2)
            val workers = listOf(SolveResult.Unknown(TerminationReason.Unsupported), terminal).mapIndexed { i, v ->
                oneShotSolveWorker(i, v) {
                    closed[i]++
                    if (i == 1) cancelled = true
                }
            }
            val result = Portfolio.thompson(workers).use { it.solve(ExecutionControl { cancelled }) }
            assertEquals(terminal::class, result::class)
            if (result is SolveResult.Sat) assertEquals(emptySample, result.assignment)
            assertEquals(listOf(1, 1), closed.toList())
            assertTrue(cancelled)
        }
    }

    @Test
    fun `retiring every arm should retain accepted optimization terminals through cancellation`() {
        val optTerminals = listOf(
            MinimizeResult.Optimal(emptySample, 0.0),
            MinimizeResult.Infeasible(),
            MinimizeResult.Unbounded(emptySample, 0.0, emptyList()),
        )
        for (terminal in optTerminals) {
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
    fun `retired solve arms should preserve declined termination reasons`() {
        for (reason in listOf(TerminationReason.Unsupported, TerminationReason.RepresentationDeclined)) {
            val solveWorkers = listOf(TerminationReason.BudgetExhausted, reason).mapIndexed { i, stop ->
                oneShotSolveWorker(i, SolveResult.Unknown(stop))
            }
            val unknown = assertIs<SolveResult.Unknown>(Portfolio.thompson(solveWorkers).use { it.solve() })
            assertEquals(reason, unknown.reason)
        }
    }

    @Test
    fun `unsettled incumbents should preserve declined termination reasons`() {
        for (reason in listOf(TerminationReason.Unsupported, TerminationReason.RepresentationDeclined)) {
            val first = TrackingResumableSearch(
                MinimizeResult.Unknown(TerminationReason.BudgetExhausted),
                MinimizeResult.BestFound(emptySample, 0.0, TerminationReason.BudgetExhausted),
            )
            val optWorkers = listOf(
                trackingWorker("incumbent", 0, first),
                trackingWorker("declined", 1, TrackingResumableSearch(MinimizeResult.Unknown(reason))),
            )
            val found = assertIs<MinimizeResult.BestFound>(Portfolio.thompson(optWorkers).use { it.minimize() })
            assertEquals(reason, found.reason)
            assertEquals(emptySample, found.sample)
        }
    }

    @Test
    fun `a caught reseed close failure should retire the arm and retain its incumbent`() {
        var slices = 0
        val handle = TrackingResumableSearch(
            null, MinimizeResult.BestFound(emptySample, 0.0, TerminationReason.BudgetExhausted),
            onRun = { slices++ }, closeFailure = "close failure",
        )
        val spending = object : ResumableSearch by handle {
            override val work: Long get() = slices.toLong()
        }
        val result = Portfolio.thompson(
            listOf(trackingWorker("failed", 7, spending).also { it.family = ArmFamily.LocalSearch }),
            reseedStaleThreshold = 1,
        ).use { it.minimize(ExecutionControl { slices >= 3 }) }

        assertEquals(emptySample, assertIs<MinimizeResult.BestFound>(result).sample)
        val arm = result.stats.portfolio.arms.single()
        assertEquals("close failure", assertNotNull(arm.failure).message)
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
                statsSearch({ first && it == 0 }, onSlice = { slices++ }) {
                    SolveStats(search = SearchStats(glueClauses = SumResult(if (first) 3.0 else clauses)))
                }
            }) { _, _, _, _ -> error("resumable required") }.also { it.family = ArmFamily.LocalSearch }

            val result = Portfolio(
                listOf(worker), fixedBandit(1, 0), baseSliceWork = 1, maxSliceWork = 1,
                reseedStaleThreshold = 1, diagnostics = PortfolioDiagnostics(10),
            ).use { it.minimize(ExecutionControl { slices >= 3 }) }

            assertEquals(2, opened)
            assertEquals(3.0 + clauses, result.stats.portfolio.arms.single().credit["Glue"], "clauses=$clauses")
        }
    }

    @Test
    fun `ordinary optimization arm failures should be diagnosed and retired while siblings solve`() {
        for (phase in listOf("opening", "slice", "one-shot")) {
            val failedHandle = TrackingResumableSearch(null, onRun = { error("arm failure") })
            val worker = PortfolioWorker.ofMinimize(
                "failed", 17,
                resumable = when (phase) {
                    "opening" -> { _ -> error("arm failure") }
                    "slice" -> { _ -> failedHandle }
                    else -> null
                },
            ) { _, _, _, _ -> sequence { error("arm failure") } }
            val sibling = TrackingResumableSearch(MinimizeResult.Optimal(emptySample, 0.0))

            val result = Portfolio.thompson(listOf(worker, trackingWorker("sibling", 18, sibling))).use {
                it.minimize()
            }

            assertEquals(emptySample, assertIs<MinimizeResult.Optimal>(result).sample)
            val arm = result.stats.portfolio.arms.first()
            assertEquals(1L, arm.failures)
            assertEquals(0L, arm.faults)
            assertEquals(17, assertNotNull(arm.failure).armId)
            assertNull(result.stats.portfolio.arms.last().failure)
        }
    }

    @Test
    fun `ordinary solve arm failures should be diagnosed and retired while siblings solve`() {
        val failing = ThrowingSolver()
        val solveRes = Portfolio.thompson(
            listOf(
                PortfolioWorker.of("failing", 0, failing.session(), BacktrackParams(randomSeed = 0L)),
                PortfolioWorker.of("bt", 1, CountingResumableSolver(20).session(), BacktrackParams(randomSeed = 0L)),
            ),
        ).use { it.solve() }
        assertIs<SolveResult.Sat>(solveRes)
        assertEquals(1, failing.solves)
        assertEquals(0, assertNotNull(solveRes.stats.portfolio.arms.first().failure).armId)
        assertNull(solveRes.stats.portfolio.arms.last().failure)
    }

    @Test
    fun `retired handles should close cleanly without rescheduling`() {
        var dirtyRuns = 0
        val dirty = TrackingResumableSearch(MinimizeResult.Unknown(TerminationReason.Unsupported), onRun = {
            dirtyRuns++
        })
        val active = object : SlicedSearch() {
            override fun advance(slice: Slice) = if (sliceCount == 1) null else MinimizeResult.Optimal(emptySample, 0.0)
        }
        var polls = 0
        assertIs<MinimizeResult.Optimal>(
            Portfolio(listOf(trackingWorker("dirty", 0, dirty), trackingWorker("active", 1, active)), fixedBandit(2, 0))
                .minimize(ExecutionControl { ++polls > 20 }),
        )
        assertEquals(1, dirtyRuns)
        assertEquals(2, active.sliceCount)
        assertEquals(1, dirty.closes)
        assertEquals(1, active.closes)
    }

    @Test
    fun `failed handles should close cleanly without rescheduling`() {
        var failedRuns = 0
        val failed = TrackingResumableSearch(null, onRun = {
            failedRuns++
            error("run failure")
        })
        var polls = 0
        assertIs<MinimizeResult.Unknown>(
            Portfolio.thompson(listOf(trackingWorker("failed", 0, failed))).minimize(ExecutionControl { ++polls > 20 }),
        )
        assertEquals(1, failedRuns)
        assertEquals(1, failed.closes)
    }

    @Test
    fun `paused handles should close cleanly on cancellation`() {
        var cancelled = false
        val paused = TrackingResumableSearch(null, onRun = { cancelled = true })
        assertIs<MinimizeResult.Unknown>(
            Portfolio.thompson(listOf(trackingWorker("paused", 0, paused))).minimize(ExecutionControl { cancelled }),
        )
        assertEquals(1, paused.closes)
    }

    @Test
    fun `accepted output failure should survive handle close error with suppressed exception`() {
        val sample = Sample(BooleanArray(0), longArrayOf(1))
        val acceptedHandle = TrackingResumableSearch(
            MinimizeResult.Optimal(sample, 1.0),
            MinimizeResult.BestFound(sample, 1.0, TerminationReason.BudgetExhausted),
            closeFailure = "close failure",
        )
        val primaryAccepted = IllegalStateException("accepted output failure")
        val caughtAccepted = assertFailsWith<IllegalStateException> {
            Portfolio.thompson(listOf(trackingWorker("failing", 0, acceptedHandle))).minimize(
                ExecutionControl.Never, null, PortfolioIncumbents.floating(), onAccepted = { throw primaryAccepted },
            )
        }
        assertSame(primaryAccepted, caughtAccepted)
        assertEquals(1, acceptedHandle.closes)
        assertIs<IllegalStateException>(caughtAccepted.suppressedExceptions.single())
    }

    @Test
    fun `stats failure should survive handle close error`() {
        val primaryStats = IllegalStateException("stats failure")
        val statsHandle = TrackingResumableSearch(null, closeFailure = "close failure")
        val statsFailing = object : ResumableSearch by statsHandle {
            override val stats: SolveStats get() = throw primaryStats
        }
        assertSame(primaryStats, assertFailsWith<IllegalStateException> {
            Portfolio.thompson(listOf(trackingWorker("failing", 0, statsFailing))).minimize()
        })
        assertEquals(1, statsHandle.closes)
    }

    @Test
    fun `handle close failure should still close remaining sibling handles`() {
        val closeFail = TrackingResumableSearch(null, closeFailure = "close failure")
        val terminal = TrackingResumableSearch(
            MinimizeResult.Optimal(emptySample, 0.0),
            MinimizeResult.BestFound(emptySample, 0.0, TerminationReason.BudgetExhausted),
        )
        assertFailsWith<IllegalStateException> {
            Portfolio.thompson(listOf(trackingWorker("f", 0, closeFail), trackingWorker("t", 1, terminal))).minimize()
        }
        assertEquals(1, closeFail.closes)
        assertEquals(1, terminal.closes)
    }

    @Test
    fun `nonresumable session optimization should retain stacked assumptions`() {
        val solver = BacktrackSolver(Problem(0, 1, arrayOf(IntDomain(0L, 1L)), emptyArray()).bake())
        val session = object : StatelessSession<BacktrackParams>(solver) {
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch? = null
        }
        session.push(Assumptions.None.withInt(0, 1L))
        val worker = PortfolioWorker.of(
            "pinned", 0, session, BacktrackParams(randomSeed = 0L), LinearObjective(intCoefficients = longArrayOf(1L)),
        )
        assertEquals(
            1.0,
            assertIs<MinimizeResult.Optimal>(Portfolio.thompson(listOf(worker)).use { it.minimize() }).objectiveValue,
        )
    }

    @Test
    fun `cancelled optimization construction should retire cleanly without recording a failure`() {
        var optOpenings = 0
        val sibling = TrackingResumableSearch(MinimizeResult.Optimal(emptySample, 0.0))
        val optSolver = object : ResumableOptimizer<BacktrackParams> by TrackingResumableOptimizer(sibling) {
            override fun session() = StatelessSession(this)
            override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                optOpenings++
                assertTrue(params.cancellation.deadline() != null)
                throw SearchInitializationCancelled(SolveStats.EMPTY, 17L)
            }
        }
        val optResult = Portfolio.thompson(
            listOf(
                PortfolioWorker.of(
                    "opening",
                    0,
                    optSolver.session(),
                    BacktrackParams(randomSeed = 0L),
                    LinearObjective(),
                ),
                trackingWorker("sibling", 1, sibling),
            ),
        ).use { it.minimize() }
        assertIs<MinimizeResult.Optimal>(optResult)
        assertEquals(1, optOpenings)
        assertNull(optResult.stats.portfolio.arms.first().failure)
        assertEquals(1, sibling.closes)
    }

    @Test
    fun `failed solve construction should retire and leave deferred siblings eligible`() {
        var solveOpenings = 0
        val solveSolver = object : ResumableSolver<BacktrackParams> by CountingResumableSolver(1) {
            override fun session() = StatelessSession(this)
            override fun resumableSolve(params: BacktrackParams): ResumableSolve {
                solveOpenings++
                assertTrue(params.cancellation.deadline() != null)
                error("opening failure")
            }
        }
        val solveSibling = CountingResumableSolver(1)
        val solveResult = Portfolio.thompson(
            listOf(
                PortfolioWorker.of("opening", 0, solveSolver.session(), BacktrackParams(randomSeed = 0L)),
                PortfolioWorker.of("sibling", 1, solveSibling.session(), BacktrackParams(randomSeed = 0L))
                    .also { it.improvementOnly = true },
            ),
        ).use { it.solve() }
        assertIs<SolveResult.Sat>(solveResult)
        assertEquals(1, solveOpenings)
        assertNotNull(solveResult.stats.portfolio.arms.first().failure)
        assertEquals(1, solveSibling.opened.size)
    }
}
