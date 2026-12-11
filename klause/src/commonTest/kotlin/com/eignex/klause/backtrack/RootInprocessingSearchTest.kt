package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.klause.util.SharingMemoryStatus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RootInprocessingSearchTest {
    private fun problem(): Problem = Problem(6, 0, emptyArray(), arrayOf<Factor>(
        Clause(intArrayOf(9)),
        Clause(intArrayOf(0, 2, 8)),
        Clause(intArrayOf(4, 6)),
        Clause(intArrayOf(4, 7)),
        Clause(intArrayOf(2, 6, 10, 8)),
        Clause(intArrayOf(2, 6, 11, 8)),
    ))

    private fun params(native: Boolean, exchange: ClauseExchange? = null): BacktrackParams = BacktrackParams(
        nativeSat = native, variableSelector = InputOrder, valueSelector = IndomainMax, randomSeed = 1L,
        lubyRestartBase = 1L, rootSimplification = true, rootProbeBatch = 10, clauseExchange = exchange,
    )

    @Test
    fun `ordinary search should consume root probes without a restart schedule`() {
        for (native in listOf(false, true)) {
            var observedNative: Boolean? = null
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    observedNative = session.usesNativeSat
                }
                override fun onRestart(session: PropagationSession) = Unit
            }
            val configured = params(native, exchange).copy(lubyRestartBase = null, inprocessingInterval = 1L,
                inprocessingWork = 4096L, inprocessingRootWork = 512L, inprocessingProbeWork = 512L,
                rootRebuildCaptureVisits = 1024)

            val result = BacktrackSolver(problem().bake()).solve(configured)

            assertIs<SolveResult.Sat>(result)
            assertEquals(0.0, result.stats.search.restarts.sum)
            assertTrue(result.stats.search.learning.getValue("inprocessWorkTriggers") > 0L)
            assertTrue(result.stats.search.learning.getValue("inprocessProbeUnits") > 0L)
            assertTrue(result.stats.search.learning.getValue("inprocessRootRebuildComplete") > 0L)
            assertEquals(native, observedNative)
            assertEquals(if (native) 1L else 0L,
                result.stats.search.learning["propagationNativeSatSessions"] ?: 0L)
            assertEquals(if (native) 0L else 1L,
                result.stats.search.learning["propagationGeneralSessions"] ?: 0L)
        }
    }

    @Test
    fun `resumed search should retain root work without a restart schedule`() {
        for (native in listOf(false, true)) {
            val configured = params(native).copy(lubyRestartBase = null, inprocessingInterval = 1L,
                inprocessingWork = 4096L, inprocessingRootWork = 512L, inprocessingProbeWork = 512L)
            val search = BacktrackSolver(problem().bake()).resumableSolve(configured)

            val result = search.use { finish(it) }

            assertIs<SolveResult.Sat>(result)
            assertEquals(0.0, result.stats.search.restarts.sum)
            assertTrue(result.stats.search.learning.getValue("inprocessProbeUnits") > 0L)
            assertEquals(if (native) 1L else 0L,
                result.stats.search.learning["propagationNativeSatSessions"] ?: 0L)
            assertEquals(if (native) 0L else 1L,
                result.stats.search.learning["propagationGeneralSessions"] ?: 0L)
        }
    }

    @Test
    fun `ordinary integer search should consume endpoint probing without existing atoms`() {
        val source = Problem(0, 2, arrayOf(IntDomain(0, 2), IntDomain(0, 2)), arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.LE, 0),
        ))
        val configured = BacktrackParams(nativeSat = true, variableSelector = InputOrder,
            valueSelector = IndomainMax, rootProbeBatch = 4, inprocessingInterval = 1L,
            inprocessingWork = 4096L, inprocessingProbeWork = 512L)

        val result = BacktrackSolver(source.bake()).solve(configured)

        assertIs<SolveResult.Sat>(result)
        assertTrue(result.stats.search.learning.getValue("inprocessProbeEndpointUnits") > 0L)
        assertEquals(1L, result.stats.search.learning.getValue("propagationGeneralSessions"))
        assertEquals(0L, result.stats.search.learning["propagationNativeSatSessions"] ?: 0L)
    }

    @Test
    fun `root publication should retain its scan across work slices`() {
        for (native in listOf(false, true)) {
            val source = Problem(5000, 0, emptyArray(), problem().factors)
            val configured = params(native).copy(lubyRestartBase = null, inprocessingInterval = 1L,
                inprocessingWork = 4096L, inprocessingRootWork = 512L, inprocessingProbeWork = 512L)
            val search = BacktrackSolver(source.bake()).resumableSolve(configured)

            val result = search.use { finish(it) }

            assertIs<SolveResult.Sat>(result)
            val work = result.stats.search.learning.getValue("inprocessPublicationWork")
            assertTrue(work in 5000L until 10_000L)
        }
    }

    @Test
    fun `closing an unfinished search should release grown CP and shared learned stores`() {
        val cpRows = 1024
        val sharedRows = 512
        for (native in listOf(false, true)) {
            val clause = Clause(intArrayOf(0, 2))
            val source = Problem(sharedRows + 3, 0, emptyArray(), arrayOf<Factor>(
                clause, Clause(intArrayOf(0, 3)),
            ))
            lateinit var propagation: PropagationSession
            lateinit var shared: SearchSession
            val peer = object : SearchComponent {
                override fun initialize(context: SearchContext): ComponentResult {
                    shared = context as SearchSession
                    return ComponentResult.Consistent
                }
            }
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    propagation = session
                    assertEquals(native, session.usesNativeSat)
                    repeat(cpRows) { session.addLearnedClause(clause, 9) }
                    repeat(sharedRows) { shared.learn(SearchExplanation(intArrayOf(0, 4 + it * 2))) }
                    shared.learn(SearchExplanation(intArrayOf(0)))
                    assertIs<ComponentResult.Consistent>(shared.propagate())
                    shared.learn(SearchExplanation(intArrayOf(0, 4 + sharedRows * 2)))
                }
                override fun onRestart(session: PropagationSession) = Unit
            }
            val configured = params(native, exchange).copy(componentFactory = { listOf(peer) })
            val search = BacktrackSolver(source.bake()).resumableSolve(configured)
            val before = search.use {
                val sample = SharingMemoryObservation(1_000_000L, 65_536, { false }, {})
                val retained = assertNotNull(sample.snapshot { shared.retainedLearningMemory(sample) }.completeValues)
                assertEquals(cpRows, propagation.learnedClauseCount)
                assertEquals(sharedRows + 2, shared.learnedClauseCount)
                assertNotNull(shared.reasonFor(0))
                assertEquals(1L, retained.getValue("sharedLearnedPendingEntries"))
                propagation.learnedLifecycle() to shared.learnedLifecycle()
            }

            val sample = SharingMemoryObservation(1_000_000L, 65_536, { false }, {})
            val released = assertNotNull(sample.snapshot { shared.retainedLearningMemory(sample) }.completeValues)
            assertEquals(SharingMemoryStatus.STALE, propagation.sharingMemory().status)
            assertEquals(0, propagation.learnedClauseCount)
            assertEquals(0, shared.learnedClauseCount)
            assertNull(shared.reasonFor(0))
            assertEquals(0L, released.getValue("sharedLearnedPayloadBytes"))
            assertEquals(0L, released.getValue("sharedReasonPayloadBytes"))
            assertEquals(0L, released.getValue("sharedLearnedPendingEntries"))
            assertEquals(before, propagation.learnedLifecycle() to shared.learnedLifecycle())
        }
    }

    @Test
    fun `optimization should charge growth triggered probing after source clause import`() {
        for ((native, resumed) in listOf(false to false, false to true, true to false, true to true)) {
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    session.importClause(SharedClause(intArrayOf(0, 2, 8), longArrayOf(), 3), 6)
                }
                override fun onRestart(session: PropagationSession) = Unit
            }
            val configured = params(native, exchange).copy(lubyRestartBase = null, inprocessingGrowth = 1,
                inprocessingWork = 4096L, inprocessingRootWork = 512L, inprocessingProbeWork = 512L,
                lpConfig = LpConfig.OFF)
            val solver = BacktrackSolver(problem().bake())
            val objective = LinearObjective(boolWeights = LongArray(6) { 1L })

            val result = if (!resumed) solver.minimize(objective, configured) else {
                solver.resumable(objective, configured).use { search ->
                    var result: MinimizeResult? = null
                    repeat(100) {
                        if (result == null) result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) { }
                    }
                    assertNotNull(result)
                }
            }

            assertIs<MinimizeResult.Optimal>(result)
            assertEquals(0.0, result.stats.search.restarts.sum)
            val learning = result.stats.search.learning
            val detail = "native=$native resumed=$resumed learning=$learning"
            assertTrue((learning["inprocessWorkTriggers"] ?: 0L) > 0L, detail)
            assertTrue((learning["inprocessProbeWork"] ?: 0L) > 0L, detail)
        }
    }

    @Test
    fun `real restarts should consume probing units and refreshed imported binaries`() {
        for (native in listOf(false, true)) {
            var retained: PropagationSession? = null
            var rootValue: Boolean? = null
            var importedUses = 0L
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) {
                    if (retained == null) session.importClause(SharedClause(intArrayOf(2, 6, 8), longArrayOf(), 3), 6)
                    retained = session
                }
                override fun onSearchClose(session: PropagationSession) {
                    rootValue = session.boolValue(2)
                    session.drainImportUses { origin, uses -> if (origin == 6) importedUses += uses }
                }
            }

            val result = BacktrackSolver(problem().bake()).solve(params(native, exchange))

            assertIs<SolveResult.Sat>(result)
            val session = assertNotNull(retained)
            assertEquals(true, rootValue)
            assertTrue(session.learnedLifecycle().getValue("learningClauseConsumed") > 0L)
            assertTrue(result.stats.search.inprocessProbes.sum > 0.0)
            assertTrue(result.stats.search.inprocessVisits.sum > 0.0)
            assertTrue(importedUses > 0L)
        }
    }

    @Test
    fun `restart should propagate an imported unit before branching`() {
        val source = Problem(0, 4, Array(4) { IntDomain(0, 1) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, -1), intArrayOf(2, 3), LinearOp.LE, 0),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 1),
        )).bake()
        var recipient: PropagationSession? = null
        var upperAtImport: Long? = null
        var upperBeforeBranch: Long? = null
        var sharedUpperBeforeBranch: Long? = null
        var nativeLevelBeforeBranch: Int? = null
        var pauseAtImport = true
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) {
                if (recipient != null) return
                upperAtImport = session.intDomain(2).max
                session.importClause(SharedClause(intArrayOf(), longArrayOf(2L, 0L, 1L, 1L), lbd = 1), 6)
                recipient = session
            }
        }
        val params = BacktrackParams(variableSelector = InputOrder, valueSelector = IndomainMax,
            lubyRestartBase = 1L, rootSimplification = false, lpConfig = LpConfig.OFF, maxDecisions = 32L,
            clauseExchange = exchange, branchObserver = object : SearchBranchAttemptObserver {
                override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                    val session = recipient ?: return
                    if (upperBeforeBranch != null) return
                    upperBeforeBranch = session.intDomain(2).max
                    sharedUpperBeforeBranch = context.intUpperBound(2)
                    nativeLevelBeforeBranch = session.explanationState.intMaxLevel[2]
                }
            })

        BacktrackSolver(source).resumable(LinearObjective(intCoefficients = longArrayOf(1, 2, 1, 1)), params).use {
            val stopAtImport = ExecutionControl { pauseAtImport && recipient != null }
            assertNull(it.runSlice(stopAtImport, Long.MAX_VALUE, -1L) {})
            assertNull(upperBeforeBranch)
            pauseAtImport = false
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }

        assertEquals(1L, upperAtImport)
        assertEquals(0L, upperBeforeBranch)
        assertEquals(0L, sharedUpperBeforeBranch)
        assertEquals(0, nativeLevelBeforeBranch)
    }

    @Test
    fun `suspension should preserve the root deductions and logical search result`() {
        for (native in listOf(false, true)) {
            var retained: PropagationSession? = null
            var rootValue: Boolean? = null
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) {
                    retained = session
                }
                override fun onSearchClose(session: PropagationSession) {
                    rootValue = session.boolValue(2)
                }
            }
            val search = BacktrackSolver(problem().bake()).resumableSolve(params(native, exchange))
            val result = search.use {
                assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 0L))
                finish(it)
            }

            assertIs<SolveResult.Sat>(result)
            val session = assertNotNull(retained)
            assertEquals(true, rootValue)
            assertTrue(session.learnedLifecycle().getValue("learningClauseConsumed") > 0L)
            assertTrue(result.stats.search.inprocessProbes.sum > 0.0)
        }
    }

    @Test
    fun `a probing unit should reach peers without a private decision level`() {
        for (native in listOf(false, true)) {
            var retained: PropagationSession? = null
            var observedLevel = -1
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    retained = session
                }
                override fun onRestart(session: PropagationSession) = Unit
            }
            val peer = object : SearchComponent {
                override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                    if (decision == SearchDecision.Bool(4) && context.decisionLevel == 0) {
                        observedLevel = assertNotNull(retained).decisionLevel
                    }
                    return ComponentResult.Consistent
                }
            }
            val params = params(native, exchange).copy(componentFactory = { listOf(peer) })

            val result = BacktrackSolver(problem().bake()).solve(params)

            assertIs<SolveResult.Sat>(result)
            assertEquals(0, observedLevel)
        }
    }

    @Test
    fun `restarting assumption searches should keep root passes disabled`() {
        for (native in listOf(false, true)) {
            val guarded = Problem(5, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(0, 2)), Clause(intArrayOf(5, 6, 8)), Clause(intArrayOf(5, 6, 9)),
            ))
            val configured = params(native).copy(assumptions = Assumptions(bools = mapOf(2 to true)))

            val result = BacktrackSolver(guarded.bake()).solve(configured)

            assertIs<SolveResult.Sat>(result)
            assertTrue(result.assignment.bools[3])
            assertEquals(0.0, result.stats.search.inprocessProbes.sum)
            assertEquals(0.0, result.stats.search.inprocessVisits.sum)
        }
    }

    @Test
    fun `selected retirement should wait until its root premise reaches a peer`() {
        for (native in listOf(false, true)) {
            val source = Problem(4, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3)), Clause(intArrayOf(4, 6)),
            ))
            var retained: PropagationSession? = null
            var target = -1
            var activeAtPublication: Boolean? = null
            var retiredOnClose = false
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    assertEquals(native, session.usesNativeSat)
                    retained = session
                    target = session.learnedClauseCount
                    session.importClause(SharedClause(intArrayOf(0, 4), longArrayOf(), 2), origin = 7)
                }
                override fun onRestart(session: PropagationSession) = Unit
                override fun onSearchClose(session: PropagationSession) {
                    retiredOnClose = !session.isLearnedClause(target)
                }
            }
            val peer = object : SearchComponent {
                override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                    if (decision == SearchDecision.Bool(0) && context.decisionLevel == 0) {
                        val session = assertNotNull(retained)
                        assertEquals(0, session.decisionLevel)
                        activeAtPublication = session.isLearnedClause(target)
                    }
                    return ComponentResult.Consistent
                }
            }
            val configured = params(native, exchange).copy(lubyRestartBase = null, rootProbeBatch = 2,
                inprocessingInterval = 1L, inprocessingWork = 4096L, inprocessingRootWork = 256L,
                inprocessingProbeWork = 512L, componentFactory = { listOf(peer) })

            val result = BacktrackSolver(source.bake()).solve(configured)

            assertIs<SolveResult.Sat>(result)
            assertEquals(true, activeAtPublication)
            assertTrue(retiredOnClose)
            assertTrue(result.assignment.bools[0])
        }
    }

    @Test
    fun `a paused peer publication should retain selected ownership until resumed`() {
        for (native in listOf(false, true)) {
            val source = Problem(4, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(0, 2)), Clause(intArrayOf(0, 3)), Clause(intArrayOf(4, 6)),
            ))
            var retained: PropagationSession? = null
            var target = -1
            var block = true
            var deliveries = 0
            var retiredOnClose = false
            val exchange = object : ClauseExchange {
                override fun onSearchStart(session: PropagationSession) {
                    assertEquals(native, session.usesNativeSat)
                    retained = session
                    target = session.learnedClauseCount
                    session.importClause(SharedClause(intArrayOf(0, 4), longArrayOf(), 2), origin = 7)
                }
                override fun onRestart(session: PropagationSession) = Unit
                override fun onSearchClose(session: PropagationSession) {
                    retiredOnClose = !session.isLearnedClause(target)
                }
            }
            val peer = object : SearchComponent {
                override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
                    if (decision == SearchDecision.Bool(0) && context.decisionLevel == 0) {
                        deliveries++
                        assertTrue(assertNotNull(retained).isLearnedClause(target))
                        if (block) {
                            return ComponentResult.Indeterminate
                        }
                    }
                    return ComponentResult.Consistent
                }
            }
            val configured = params(native, exchange).copy(lubyRestartBase = null, rootProbeBatch = 2,
                inprocessingInterval = 1L, inprocessingWork = 4096L, inprocessingRootWork = 256L,
                inprocessingProbeWork = 512L, componentFactory = { listOf(peer) })
            val search = BacktrackSolver(source.bake()).resumableSolve(configured)

            val result = search.use {
                assertNull(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, Long.MAX_VALUE))
                val session = assertNotNull(retained)
                assertTrue(session.isLearnedClause(target))
                assertEquals(0, session.decisionLevel)
                block = false
                finish(it)
            }

            assertIs<SolveResult.Sat>(result)
            assertTrue(deliveries >= 2)
            assertTrue(retiredOnClose)
            assertTrue(result.assignment.bools[0])
        }
    }

    @Test
    fun `a completed probing contradiction should close the real root`() {
        for (native in listOf(false, true)) {
            val unsat = Problem(4, 0, emptyArray(), arrayOf<Factor>(
                Clause(intArrayOf(0, 2)), Clause(intArrayOf(4, 6)), Clause(intArrayOf(4, 7)),
                Clause(intArrayOf(5, 6)), Clause(intArrayOf(5, 7)),
            ))
            var retained: PropagationSession? = null
            val exchange = object : ClauseExchange {
                override fun onRestart(session: PropagationSession) {
                    retained = session
                }
            }

            val result = BacktrackSolver(unsat.bake()).solve(params(native, exchange))

            assertIs<SolveResult.Unsat>(result)
            assertTrue(assertNotNull(retained).isUnsatAtRoot)
        }
    }

    private fun finish(search: ResumableSolve): SolveResult {
        repeat(100) {
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L)?.let { return it }
        }
        error("small root inprocessing fixture did not finish")
    }
}
