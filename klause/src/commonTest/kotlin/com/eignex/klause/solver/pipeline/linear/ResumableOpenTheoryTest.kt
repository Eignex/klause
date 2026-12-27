package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.OpenHintUsageStats
import com.eignex.klause.stats.OpenTheoryClauseStats
import com.eignex.klause.stats.SmtStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds

class ResumableOpenTheoryTest {
    private fun resumable(source: OpenSourcePreparation.Planned) = ResumableOpenTheory(
        OpenTheoryEngine(source, ExecutionControl.Never, reuseOpeningBoundAttempt = true), TheoryParams(),
    )

    private fun resumable(problem: Problem): ResumableOpenTheory {
        val request = OpenTheoryRequest(problem, componentPlan = problem.componentPlan())
            .withPresolve(PresolveConfig.NONE)
        return ResumableOpenTheory(OpenTheoryPipeline.engineFor(request), TheoryParams())
    }

    // One slice bounded by work alone.
    private fun ResumableOpenTheory.slice(token: ExecutionControl = ExecutionControl.Never, work: Long = 1L) =
        runSlice(token, sliceMillis = Long.MAX_VALUE, sliceWork = work)

    @Test
    fun `paused preparation should survive close and between slice cancellation`() {
        for (cancel in listOf(false, true)) {
            val source = preparedChain()
            var stopped = false
            val search = resumable(source)
            val token = ExecutionControl { stopped }

            assertNull(search.slice(token))
            val paused = search.stats
            assertEquals(source.prepared.stats, paused.presolve)
            assertEquals(17.milliseconds, assertNotNull(paused.presolve?.effort).elapsed)
            assertEquals(listOf(PresolvePass.PROBE_OPEN_RANGES.id), paused.presolve?.passes)
            assertEquals(31L, paused.presolve?.effort?.work)
            assertEquals(0L, paused.run.wallMs)
            assertTrue(paused.openTheory.openWork > 0L)

            stopped = cancel
            search.close()
            search.close()

            assertEquals(paused, search.stats)
        }
    }

    @Test
    fun `cancelling a resumed search should retain preparation exactly once`() {
        val source = preparedChain()
        val search = resumable(source)
        assertNull(search.slice())
        val paused = search.stats

        val result = assertIs<OpenTheoryResult.Unknown>(search.slice(ExecutionControl { true }))
        search.close()

        assertEquals(TerminationReason.Cancelled, result.reason)
        assertEquals(paused.presolve, result.stats.presolve)
        assertTrue(result.stats.openTheory.openWork >= paused.openTheory.openWork)
        assertTrue(result.stats.search.glueClauses.sum >= paused.search.glueClauses.sum)
        assertEquals(result.stats, search.stats)
    }

    @Test
    fun `a decided search should retain its native preparation snapshot`() {
        val source = preparedChain()
        val search = resumable(source)

        val result = assertIs<OpenTheoryResult.Sat>(search.slice(work = Long.MAX_VALUE))
        search.close()

        assertEquals(source.prepared.stats, result.stats.presolve)
        assertEquals(result.stats, search.stats)
    }

    @Test
    fun `setup cancellation should retain completed preparation`() {
        val source = preparedChain()
        var stopped = false
        val engine = OpenTheoryEngine(
            source.route,
            {
                stopped = true
                source
            },
            ExecutionControl.Never,
            reuseOpeningBoundAttempt = true,
            sourceSemantics = source.prepared.source.semantics,
        )
        val search = ResumableOpenTheory(engine, TheoryParams(cancellation = ExecutionControl { stopped }))

        val result = assertIs<OpenTheoryResult.Unknown>(search.slice())
        search.close()

        assertEquals(TerminationReason.Cancelled, result.reason)
        assertEquals(source.prepared.stats, result.stats.presolve)
        assertEquals(0L, result.stats.openTheory.openWork)
        assertEquals(result.stats, search.stats)
    }

    private fun preparedChain(): OpenSourcePreparation.Planned {
        val problem = chain(8, total = 20)
        val prepared = PreparedSource(
            problem, problem, infeasible = false, objective = null,
            passesFired = listOf(PresolvePass.PROBE_OPEN_RANGES), rebuild = SourceRebuilds.NONE,
            budget = PresolveBudget(1_000).apply { charge(31) }, elapsed = 17.milliseconds,
        )
        return OpenSourcePreparation.Planned(prepared, problem, problem.componentPlan())
    }

    private fun solveWithoutPresolve(source: Problem): OpenTheoryResult {
        val request = OpenTheoryRequest(source).withPresolve(PresolveConfig.NONE)
        return assertIs<OpenTheoryExecution.Satisfy>(OpenTheoryPipeline.execute(request)).result
    }

    @Test
    fun `mixed point guidance should keep finite holes`() {
        val holes = assertNotNull(IntDomain(0, 2).excludeValues(longArrayOf(1)))
        val source = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 1.0),
            intDomains = arrayOf(holes),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )

        assertIs<OpenTheoryResult.Unsat>(solveWithoutPresolve(source))
    }

    @Test
    fun `mixed point guidance should keep finite global enforcement`() {
        val source = realProblem(
            AllDifferent(intArrayOf(0, 1)),
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
            Linear(intArrayOf(1), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.EQ, 0.0),
            intDomains = Array(2) { IntDomain(0, 2) },
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )

        assertIs<OpenTheoryResult.Unsat>(solveWithoutPresolve(source))
    }

    // b_i ⇔ x_i ≥ 5 over open x_i, every pair of neighbours with exactly one b true, and Σ x_i ≤ total.
    private fun chain(n: Int, total: Int): Problem {
        val factors = ArrayList<Factor>()
        for (i in 0 until n) factors += Linear.reified(Lit.make(i, true), intArrayOf(1), intArrayOf(i), LinearOp.GE, 5)
        for (i in 0 until n - 1) {
            factors += Clause(intArrayOf(Lit.make(i, true), Lit.make(i + 1, true)))
            factors += Clause(intArrayOf(Lit.make(i, false), Lit.make(i + 1, false)))
        }
        for (i in 0 until n) factors += Linear(intArrayOf(1), intArrayOf(i), LinearOp.GE, 0)
        factors += Linear(IntArray(n) { 1 }, IntArray(n) { it }, LinearOp.LE, total)
        return Problem(n, intBounds = openBounds(n), factors = factors.toTypedArray())
    }

    private fun sliced(problem: Problem): Pair<OpenTheoryResult, Int> {
        val search = resumable(problem)
        var slices = 0
        while (true) {
            slices++
            search.slice()?.let { return it to slices }
        }
    }

    @Test
    fun `sliced search should reach a satisfiable verdict across several slices`() {
        val (result, slices) = sliced(chain(8, total = 20))

        assertIs<OpenTheoryResult.Sat>(result)
        assertTrue(slices > 1, "slices=$slices")
    }

    @Test
    fun `closing a paused search should keep its learned progress exactly once`() {
        // b_i ⇔ x_i ≥ 5 over open x_i, every pair summing to at most 9, and two clauses each wanting one b true.
        val n = 4
        val factors = ArrayList<Factor>()
        for (i in 0 until n) factors += Linear.reified(Lit.make(i, true), intArrayOf(1), intArrayOf(i), LinearOp.GE, 5)
        for (i in 0 until n) factors += Linear(intArrayOf(1), intArrayOf(i), LinearOp.GE, 0)
        for (i in 0 until n) {
            for (j in i + 1 until n) factors += Linear(intArrayOf(1, 1), intArrayOf(i, j), LinearOp.LE, 9)
        }
        factors += Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        factors += Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true)))
        val search = resumable(Problem(n, intBounds = openBounds(n), factors = factors.toTypedArray()))
        var pausedGlue = 0.0

        while (search.slice() == null) {
            pausedGlue = maxOf(pausedGlue, search.stats.search.glueClauses.sum)
            if (pausedGlue > 0.0) break
        }

        assertTrue(pausedGlue > 0.0, "pausedGlue=$pausedGlue")
        val before = search.stats

        search.close()
        search.close()

        assertEquals(before, search.stats)
    }

    @Test
    fun `paused stats should include open clause smt and hint snapshots across close`() {
        val state = OpenTheorySolveState(TheoryParams())
        val seededSession = SearchSession(emptyList())
        seededSession.learn(SearchExplanation(intArrayOf(0, 2)))
        state.capture(seededSession)
        state.smt.observeConflict(3)
        state.smt.hintUsage.callerConsulted()
        val search = ResumableOpenTheory(
            OpenTheoryEngine(preparedChain(), ExecutionControl.Never, reuseOpeningBoundAttempt = true),
            TheoryParams(),
            state,
        )

        assertNull(search.slice())
        val paused = search.stats
        assertEquals(state.smt.snapshot(), paused.smt)
        assertEquals(search.clauseStats, paused.openTheoryClauses)
        assertEquals(state.hints, paused.openHints)
        assertNotEquals(OpenTheoryClauseStats(), paused.openTheoryClauses)
        assertNotEquals(SmtStats(), paused.smt)
        assertNotEquals(OpenHintUsageStats(), paused.openHints)

        search.close()
        search.close()

        assertEquals(paused, search.stats)
    }
}
