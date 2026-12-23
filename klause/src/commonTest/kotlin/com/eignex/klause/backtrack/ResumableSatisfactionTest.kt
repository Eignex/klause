package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.PreparingSearchComponent
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchStopCause
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryStatus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.fail
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class ResumableSatisfactionTest {
    @Test
    fun `an undecided satisfaction component should retain its recorded stop cause`() {
        for ((cause, reason) in listOf(
            SearchStopCause.RepresentationDecline to TerminationReason.RepresentationDeclined,
            SearchStopCause.OperationAllowance to TerminationReason.BudgetExhausted,
            SearchStopCause.WorkAllowance to TerminationReason.BudgetExhausted,
            SearchStopCause.CheckAllowance to TerminationReason.BudgetExhausted,
            SearchStopCause.DecisionAllowance to TerminationReason.BudgetExhausted,
            SearchStopCause.Timeout to TerminationReason.Timeout,
            SearchStopCause.Cancelled to TerminationReason.Cancelled,
        )) {
            val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())
            val params = BacktrackParams(randomSeed = 0L, componentFactory = {
                listOf(object : SearchComponent {
                    override fun check(context: SearchContext): ComponentCheck {
                        context.executionControls.reportStop(cause)
                        return ComponentCheck.Indeterminate
                    }
                })
            })

            val result = solver.solve(params)

            assertEquals(reason, assertIs<SolveResult.Unknown>(result).reason, "$cause")
        }
    }

    @Test
    fun `a native cap reaching its quota should finish its pending pass before branching`() {
        solvePendingCap(capParams(1, 128L, tiered = false), slices = 32, inject = { session ->
            repeat(2) { session.addLearnedClause(Clause(intArrayOf(0, 2)), 9) }
            session.maintainCapWindow(1, 10_000L, 64L,
                { session.activeLearnedClauseCount <= 1 }) { false }
            assertEquals(1, session.activeLearnedClauseCount)
        }) { session ->
            assertFalse(session.nativeCapWindowPending)
            assertEquals(1L, session.learnedLifecycle().getValue("learnedCapRankedPasses"))
            assertEquals(1, session.activeLearnedClauseCount)
        }
    }

    @Test
    fun `a suspended native heap should finish before the next decision`() {
        val params = capParams(128, 64L, tiered = false)
        solvePendingCap(params, slices = 2048, inject = { it.overfill(params, copies = 257, lbd = 9) }) { session ->
            assertFalse(session.nativeCapWindowPending, "active=${session.activeLearnedClauseCount}")
            assertEquals(128, session.activeLearnedClauseCount)
        }
    }

    @Test
    fun `a funded native cap should finish one tier pass before branching`() {
        val params = capParams(1, 128L, tiered = true)
        for (sliceWork in listOf(1L, -1L)) {
            val result = solvePendingCap(params, slices = 32, sliceWork = sliceWork, inject = {
                it.overfill(params, copies = 6, lbd = 5)
            }) { session ->
                assertFalse(session.nativeCapWindowPending)
                assertEquals(1L, session.learnedLifecycle().getValue("learnedCapRankedPasses"))
                assertEquals(6, session.activeLearnedClauseCount)
            }

            assertEquals(1L, result.stats.search.learning.getValue("learnedCapRankedPasses"))
        }
    }

    @Test
    fun `an unfunded native cap continuation should allow search to progress`() {
        var visits = 0L
        solvePendingCap(capParams(1, 0L, tiered = true), slices = 32, inject = {
            it.overfill(capParams(1, 128L, tiered = true), copies = 6, lbd = 5)
            visits = it.nativeCapTraversalVisits
        }) { session ->
            assertTrue(session.nativeCapWindowPending)
            assertEquals(visits, session.nativeCapTraversalVisits)
        }
    }

    @Test
    fun `ordinary and resumed cost aware search should retain a private schedule through learning`() {
        val solver = BacktrackSolver(pigeonhole(3, 2).bake())
        for (resumed in listOf(false, true)) {
            var observed = false
            var native: PropagationSession? = null
            val exchange = onSearchStart { session ->
                assertNotNull(session.explanationState.factorQueue.schedule)
                observed = true
                native = session
            }
            val params = BacktrackParams(randomSeed = 1L, nativeSat = false, pbLearning = false,
                costAwarePropagation = true, clauseExchange = exchange)

            val result = if (resumed) solver.resumableSolve(params).use { runToVerdict(it, 1L) }
            else solver.solve(params)

            assertIs<SolveResult.Unsat>(result)
            assertTrue(observed)
            val retained = assertNotNull(native).learnedLifecycle()
            assertTrue(retained.getValue("propagationScheduleDispatches") > 0L)
            assertTrue(retained.getValue("propagationScheduleWork") > 0L)
        }
    }

    @Test
    fun `close should finish component cleanup before releasing its native generation`() {
        var native: PropagationSession? = null
        var closed = 0
        val exchange = onSearchStart { native = it }
        val component = object : SearchComponent, AutoCloseable {
            override fun close() {
                assertNotNull(native).boolValue(0)
                closed++
            }
        }
        val search = BacktrackSolver(pigeonhole(3, 2).bake()).resumableSolve(BacktrackParams(
            randomSeed = 0L,
            clauseExchange = exchange, componentFactory = { listOf(component) },
        ))
        repeat(10) { if (native == null) search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) }

        search.close()
        search.close()

        assertEquals(1, closed)
        assertEquals(SharingMemoryStatus.STALE, assertNotNull(native).sharingMemory().status)
        assertEquals(0, assertNotNull(native).learnedClauseCount)
    }

    @Test
    fun `ordinary and resumed search should reclaim learned memory without restarts`() {
        for (native in listOf(false, true)) {
            for (resumed in listOf(false, true)) {
                var injected = false
                val exchange = onSearchStart { session ->
                    if (injected) return@onSearchStart
                    assertEquals(native, session.usesNativeSat)
                    injected = true
                    repeat(16) { session.addLearnedClause(Clause(intArrayOf(0, 1)), 9) }
                }
                val params = BacktrackParams(nativeSat = native, randomSeed = 1L, pbLearning = false,
                    clauseExchange = exchange, learnedMemoryBytes = 0L,
                    learnedMemoryWork = 1_000_000L, maxDecisions = 100L)
                val solver = BacktrackSolver(pigeonhole(3, 2).bake())

                val result = if (resumed) solver.resumableSolve(params).use { runWithin(it, slices = 100) }
                else solver.solve(params)

                assertIs<SolveResult.Unsat>(result)
                assertEquals(0.0, result.stats.search.restarts.sum)
                assertTrue(result.stats.search.learning.getValue("learnedMemoryRECLAIMED") > 0L)
                assertTrue(result.stats.search.learning.getValue("learningClauseRetired") >= 16L)
            }
        }
    }

    @Test
    fun `closing a deferred root should dispose its peer once`() {
        var closed = 0
        val component = object : PreparingSearchComponent, AutoCloseable {
            override fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?> =
                sequenceOf(ComponentResult.Consistent).iterator()
            override fun close() {
                closed++
            }
        }
        val search = BacktrackSolver(pigeonhole(3, 2).bake()).resumableSolve(
            BacktrackParams(randomSeed = 0L, componentFactory = { listOf(component) }),
        )
        assertNull(search.runSlice(ExecutionControl.Never, 0L, 1L))

        search.close()
        search.close()

        assertEquals(1, closed)
    }

    @Test
    fun `component preparation should wait for a slice and initialize once`() {
        var batches = 0
        val component = object : PreparingSearchComponent {
            override fun prepareInitialization(context: SearchContext): Iterator<ComponentResult?> = sequence {
                repeat(3) {
                    batches++
                    yield(null)
                }
                yield(ComponentResult.Consistent)
            }.iterator()
        }
        val search = BacktrackSolver(pigeonhole(3, 2).bake()).resumableSolve(
            BacktrackParams(randomSeed = 0L, componentFactory = { listOf(component) }),
        )
        assertEquals(0, batches)
        assertNull(search.runSlice(ExecutionControl.Never, 0L, 1L))
        assertEquals(0, batches)

        val verdict = search.use { runToVerdict(it, 1L) }

        assertIs<SolveResult.Unsat>(verdict)
        assertEquals(3, batches)
    }

    private fun pigeonhole(pigeons: Int, holes: Int): Problem {
        fun lit(p: Int, h: Int) = Lit.make(p * holes + h, true)
        val factors = ArrayList<Factor>()
        for (p in 0 until pigeons) factors += Clause(IntArray(holes) { h -> lit(p, h) })
        for (h in 0 until holes) {
            for (a in 0 until pigeons) {
                for (b in a + 1 until pigeons) {
                    factors += Clause(intArrayOf(Lit.negate(lit(a, h)), Lit.negate(lit(b, h))))
                }
            }
        }
        return Problem(pigeons * holes, 0, emptyArray(), factors.toTypedArray())
    }

    private fun handle(problem: Problem): ResumableSolve =
        BacktrackSolver(problem.bake()).resumableSolve(BacktrackParams(randomSeed = 0L))

    private fun runWithin(search: ResumableSolve, slices: Int, sliceWork: Long = 1L): SolveResult {
        repeat(slices) {
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceWork)?.let { return it }
        }
        fail("no verdict within $slices slices")
    }

    private fun capParams(cap: Int, memoryWork: Long, tiered: Boolean) = BacktrackParams(nativeSat = true,
        pbLearning = false, randomSeed = 1L, maxLearnedClauses = cap, learnedMemoryWork = memoryWork,
        learnedMemoryScratchBytes = 64L, tieredLearnedDb = tiered)

    private fun PropagationSession.overfill(params: BacktrackParams, copies: Int, lbd: Int) {
        repeat(copies) { addLearnedClause(Clause(intArrayOf(0, 2)), lbd) }
        forgetIfOverCap(this, params)
    }

    private fun solvePendingCap(
        params: BacktrackParams,
        slices: Int,
        sliceWork: Long = 1L,
        inject: (PropagationSession) -> Unit,
        onBranch: (PropagationSession) -> Unit,
    ): SolveResult.Sat {
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(Clause(intArrayOf(4, 6)))).bake()
        var native: PropagationSession? = null
        var attempts = 0
        val observed = params.copy(
            clauseExchange = onSearchStart { session ->
                native = session
                inject(session)
                assertTrue(session.nativeCapWindowPending)
            },
            branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    onBranch(assertNotNull(native))
                    attempts++
                }
            },
        )

        val result = BacktrackSolver(problem).resumableSolve(observed).use { runWithin(it, slices, sliceWork) }

        assertTrue(attempts > 0)
        return assertIs<SolveResult.Sat>(result)
    }

    private fun runToVerdict(search: ResumableSolve, sliceWork: Long): SolveResult {
        while (true) search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceWork)?.let { return it }
    }

    @Test
    fun `resuming should preserve native learning and deduction counters`() {
        val solver = BacktrackSolver(pigeonhole(4, 3).bake())
        val params = BacktrackParams(randomSeed = 1L)
        val complete = solver.solve(params)

        val resumed = solver.resumableSolve(params).use { runToVerdict(it, 1L) }

        assertIs<SolveResult.Unsat>(complete)
        assertIs<SolveResult.Unsat>(resumed)
        assertTrue(complete.stats.search.learnedClauses.sum > 0.0)
        assertTrue(complete.stats.search.propagations.sum > 0.0)
        assertEquals(complete.stats.search.learnedClauses.sum, resumed.stats.search.learnedClauses.sum)
        assertEquals(complete.stats.search.propagations.sum, resumed.stats.search.propagations.sum)
    }

    @Test
    fun `a work-budgeted slice should pause before the search finishes`() {
        val search = handle(pigeonhole(6, 5))

        assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L))
        assertFalse(search.isDone)
    }

    @Test
    fun `a fired run token should end the search instead of pausing it`() {
        val search = handle(pigeonhole(6, 5))

        val verdict = search.runSlice(ExecutionControl { true }, Long.MAX_VALUE, sliceNodes = 1_000_000L)

        assertIs<SolveResult.Unknown>(verdict)
        assertTrue(search.isDone)
    }

    @Test
    fun `a constructor refutation should return even with no slice work allowance`() {
        val search = handle(pigeonhole(2, 1))

        val verdict = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 0L)

        assertIs<SolveResult.Unsat>(verdict)
    }

    @Test
    fun `cancelled construction should not report a partial root verdict`() {
        val solver = BacktrackSolver(pigeonhole(3, 2).bake())

        assertFailsWith<SearchInitializationCancelled> {
            solver.resumableSolve(BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { true }))
        }

        assertIs<SolveResult.Unsat>(runToVerdict(solver.resumableSolve(BacktrackParams(randomSeed = 0L)), 1L))
    }

    @Test
    fun `an indeterminate node-only root should end with no slice work`() {
        val component = object : SearchComponent {
            override fun initialize(context: SearchContext): ComponentResult = ComponentResult.Indeterminate
        }
        val search = BacktrackSolver(pigeonhole(3, 2).bake()).resumableSolve(
            BacktrackParams(randomSeed = 0L, componentFactory = { listOf(component) }),
        )

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0L) }

        assertIs<SolveResult.Unknown>(result)
        assertTrue(search.isDone)
    }

    @Test
    fun `resuming satisfaction should not renew the solve node allowance`() {
        val budget = NodeBudget(3L)
        val search = BacktrackSolver(pigeonhole(6, 5).bake()).resumableSolve(BacktrackParams(
            randomSeed = 0L,
            nodeBudget = budget,
        ))

        val result = search.use { runToVerdict(it, 1L) }

        assertIs<SolveResult.Unknown>(result)
        assertEquals(3L, budget.spent)
        assertEquals(3.0, result.stats.search.nodes.sum)
    }

    @Test
    fun `a resumed satisfaction query should use its current containing deadline`() {
        val clock = TestTimeSource()
        var deadline = clock.markNow() - 1.seconds
        val containing = object : ExecutionControl() {
            override fun isCancelled(): Boolean = deadline.hasPassedNow()
            override fun deadline() = deadline
        }
        val budget = NodeBudget(3L)
        val search = ResumableSatisfaction(
            BacktrackSolver(pigeonhole(6, 5).bake()),
            BacktrackParams(randomSeed = 0L, nativeSat = false, nodeBudget = budget),
            containingSlice = containing,
        )
        deadline = clock.markNow() + 10.seconds

        assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L))
        deadline = clock.markNow() + 20.seconds
        val result = search.use { runToVerdict(it, 1L) }

        assertEquals(TerminationReason.BudgetExhausted, assertIs<SolveResult.Unknown>(result).reason)
        assertEquals(3L, budget.spent)
    }

    @Test
    fun `a resumed handle should retain its bound lifetime cancellation scope`() {
        var cancelled = false
        val search = BacktrackSolver(pigeonhole(6, 5).bake()).resumableSolve(
            BacktrackParams(randomSeed = 0L).withLifetimeCancellation(ExecutionControl { cancelled }),
        )
        assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L))
        cancelled = true

        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) }

        assertIs<SolveResult.Unknown>(result)
        assertTrue(search.isDone)
    }
}
