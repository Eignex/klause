package com.eignex.klause.lp.bounding

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.lp.LpHints
import com.eignex.klause.backtrack.lp.lpBranchPick
import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScopedMetrics
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.hours

class LpEngineTest {
    @Test
    fun `a negative objective coefficient should preserve the residue of the minimum long bound`() {
        val equality = Linear(longArrayOf(-1L, 3L), intArrayOf(0, 1), LinearOp.EQ, Long.MIN_VALUE)
        val domains = arrayOf(IntDomain(Long.MAX_VALUE - 4, Long.MAX_VALUE), IntDomain(-2, 0))
        val problem = Problem(0, 2, domains, listOf(equality))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 0L))

        val modulus = LpEngine(problem, objective, LpParams(), SolveStatsSink("objective-residue")).use {
            it.objectiveModulus
        }

        assertEquals(Triple(0, 3L, 2L), modulus)
    }

    @Test
    fun `a declined scoped LP query has no prior query work`() {
        val problem = boundedLpEngineProblem().bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 2L, 2L))
        var allowance = 100_000L
        LpEngine(
            problem, objective, LpParams(lpPlan = LpPlan(bounding = true)), SolveStatsSink("scoped-node-budget"),
            nodeWorkAllowance = { allowance }, scopedSearch = true,
        ).use { engine ->
            val relaxation = assertNotNull(engine.nodeRelaxation(assertNotNull(engine.lpRelaxer),
                PropagationSession(problem)))
            assertNotNull(engine.solveNode(relaxation.model, null, ExecutionControl.Never))
            assertTrue(engine.propagator.lastMetrics.workOps > 0L)

            allowance = 0L
            assertNull(engine.solveNode(relaxation.model, null, ExecutionControl.Never))

            assertEquals(0L, engine.propagator.lastMetrics.workOps)
        }
    }

    @Test
    fun `integer box bounds compare exact fractional cutoffs`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(3, 5)), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(1)),
            LpParams(), SolveStatsSink("exact-box-cutoff")).use { engine ->
            val half = BigFraction.ofLong(2).reciprocal()
            for ((cutoff, expected) in listOf(BigFraction.ofLong(5) * half to true,
                BigFraction.ofLong(3) to true, BigFraction.ofLong(7) * half to false)) {
                assertEquals(expected, engine.linearBoundDominates(session, cutoff))
            }
        }
    }

    @Test
    fun `the smallest integer box bound retains exact dominance`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 1)), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE)),
            LpParams(), SolveStatsSink("smallest-exact-box-cutoff")).use { engine ->

            val dominated = engine.linearBoundDominates(session, BigFraction.ofLong(Long.MIN_VALUE))

            assertTrue(dominated)
        }
    }

    @Test
    fun `overflowing integer box bounds retain exact dominance`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(1, 1) }, emptyArray())
        val session = PropagationSession(problem)
        val lower = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(2)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(2) { Long.MAX_VALUE }),
            LpParams(), SolveStatsSink("overflowing-exact-box-cutoff")).use { engine ->
            for ((cutoff, expected) in listOf(lower to true, lower + BigFraction.ONE to false)) {
                assertEquals(expected, engine.linearBoundDominates(session, cutoff))
            }
        }
    }

    @Test
    fun `exact boolean box dominance survives cached contribution overflow`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(boolWeights = LongArray(2) { Long.MAX_VALUE }),
            LpParams(), SolveStatsSink("overflowing-boolean-box-cutoff")).use { engine ->
            engine.linearLowerBound(LinearObjective(boolWeights = LongArray(2) { Long.MAX_VALUE }), session)
            session.pinBool(0, true)
            session.pinBool(1, true)

            val dominated = engine.linearBoundDominates(session, BigFraction.ONE)

            assertTrue(dominated)
        }
    }

    @Test
    fun `exact boolean box dominance follows a backtrack`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray())
        val session = PropagationSession(problem)
        LpEngine(problem, LinearObjective(boolWeights = longArrayOf(5, -2)),
            LpParams(), SolveStatsSink("trailed-exact-box-cutoff")).use { engine ->
            assertFalse(engine.linearBoundDominates(session, BigFraction.ZERO))
            session.pinBool(0, true)
            assertTrue(engine.linearBoundDominates(session, BigFraction.ZERO))

            session.popToLevel(0)

            assertFalse(engine.linearBoundDominates(session, BigFraction.ZERO))
        }
    }

    @Test
    fun `completed preparation should charge reported construction once to both host ledgers`() {
        val problem = boundedLpEngineProblem()
        val objective = LinearObjective(intCoefficients = LongArray(3) { 1L })
        val base = CpToLpRelaxation(problem, objective).build(PropagationSession(problem))
        var containing = 0L
        LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true)),
            SolveStatsSink("preparation-construction-charge"), containingWork = { containing += it }).use { engine ->
            assertTrue(engine.propagator.install(base, assertNotNull(base.model.authoritativeModel())))
            val before = engine.totalSolveWork()
            val containingBefore = containing

            assertTrue(engine.propagator.prepare(ExecutionControl.Never, 100_000L))

            val prepared = assertNotNull(engine.propagator.metrics)
            assertTrue(prepared.reservedConstructionWork > 0L)
            assertTrue(prepared.constructionWork > 0L)
            assertEquals(prepared.measuredPreparationWork, engine.totalSolveWork() - before)
            assertEquals(prepared.measuredPreparationWork, containing - containingBefore)
            val charged = engine.totalSolveWork()
            assertTrue(engine.propagator.prepare(ExecutionControl.Never, 100_000L))
            assertEquals(charged, engine.totalSolveWork())
            assertEquals(containingBefore + prepared.measuredPreparationWork, containing)
        }
    }

    @Test
    fun `unreported construction failures should retain their charge in both host ledgers`() {
        val problem = boundedLpEngineProblem()
        val objective = LinearObjective(intCoefficients = LongArray(3) { 1L })
        val base = CpToLpRelaxation(problem, objective).build(PropagationSession(problem))
        for (throwBeforeCreation in listOf(false, true)) {
            var containing = 0L
            var current: LpEngine? = null
            var reported: LpScopedMetrics? = null
            val factory = object : LpEngineFactory by ProductionLpEngineFactory {
                override fun newPersistentSolver(
                    model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                    iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
                ): PersistentLpSolver {
                    if (throwBeforeCreation) error("construction failed")
                    val child = ProductionLpEngineFactory.newPersistentSolver(model, cancellation,
                        refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing)
                    return object : PersistentLpSolver by child {
                        override fun prepareLogicals(token: ExecutionControl): Basis? = error("preparation failed")
                    }
                }
            }
            LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true)),
                SolveStatsSink("failed-preparation-charge"), LpSolveContext(factory), containingWork = {
                    containing += it
                    reported = current?.propagator?.metrics
                }).use { engine ->
                current = engine
                assertTrue(engine.propagator.install(base, assertNotNull(base.model.authoritativeModel())))
                val before = engine.totalSolveWork()
                val containingBefore = containing

                assertFailsWith<IllegalStateException> {
                    engine.propagator.prepare(ExecutionControl.Never, 100_000L)
                }

                val failed = assertNotNull(reported)
                assertEquals(0L, failed.reservedConstructionWork)
                assertEquals(0L, failed.constructionWork)
                assertTrue(failed.measuredPreparationWork > 0L)
                assertEquals(failed.measuredPreparationWork, engine.totalSolveWork() - before)
                assertEquals(failed.measuredPreparationWork, containing - containingBefore)
            }
        }
    }

    @Test
    fun `intervening LP overhead should defer an otherwise scheduled node query`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("intervening-query-funding")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, boundEvery = 2, boundMaxOpsPerNode = 1L)), sink,
            nodeWorkAllowance = { 1L }).use { engine ->
            val session = PropagationSession(problem)
            engine.pruneNode(session, 100.0, -1, true)
            engine.noteNodeOverhead(128L)

            engine.pruneNode(session, 100.0, -1, true)

            assertEquals(128L, engine.totalSolveWork())
            assertEquals(0.0, sink.snapshot().lp.nodePasses.sum)
        }
    }

    @Test
    fun `metadata only queries should defer further optional node queries`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("metadata-query-funding")
        var spent = 0L
        var cancelAssembly = true
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, boundMaxOpsPerNode = 1L),
                cancellation = ExecutionControl { cancelAssembly && spent >= 128L }), sink,
            containingWork = { spent += it }).use { engine ->
            val session = PropagationSession(problem)
            val before = engine.totalSolveWork()
            engine.pruneNode(session, 100.0, -1, true)
            val first = sink.snapshot().lp
            assertTrue(engine.totalSolveWork() - before > 64L)
            cancelAssembly = false

            engine.pruneNode(session, 100.0, -1, true)

            assertTrue(first.overheadOps.sum > 0.0)
            assertEquals(0.0, first.workOps.sum)
            assertEquals(1.0, first.nodePasses.sum)
            assertEquals(first.nodePasses, sink.snapshot().lp.nodePasses)
        }
    }

    @Test
    fun `required real residual queries should bypass optional query credit`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("residual-query-funding")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, realResidual = true, boundMaxOpsPerNode = 1L)),
            sink).use { engine ->
            val session = PropagationSession(problem)

            repeat(2) { engine.pruneNode(session, 100.0, -1, true) }

            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)
        }
    }

    @Test
    fun `unfunded nodes should preserve the configured query cadence`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("query-funding-cadence")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, boundEvery = 3, boundMaxOpsPerNode = 1L)), sink,
            nodeWorkAllowance = { 1L }).use { engine ->
            val session = PropagationSession(problem)
            val before = engine.totalSolveWork()
            repeat(3) { engine.pruneNode(session, 100.0, -1, true) }
            val charged = engine.totalSolveWork() - before
            assertTrue(charged > 64L)
            val fundedAfter = charged - 64L + 1L
            val nextCadence = (fundedAfter + 2L) / 3L * 3L

            repeat((nextCadence - 1L).toInt()) { engine.pruneNode(session, 100.0, -1, true) }

            assertEquals(1.0, sink.snapshot().lp.nodePasses.sum)
            engine.pruneNode(session, 100.0, -1, true)
            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)
        }
    }

    @Test
    fun `failed queries should retain their source assembly debt`() {
        val problem = boundedLpEngineProblem()
        val sink = SolveStatsSink("failed-query-funding")
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver = error("query construction")
        }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, boundMaxOpsPerNode = 1L)), sink,
            LpSolveContext(factory)).use { engine ->
            val session = PropagationSession(problem)
            assertFailsWith<IllegalStateException> { engine.pruneNode(session, 100.0, -1, true) }

            assertFalse(engine.pruneNode(session, 100.0, -1, true))

            assertEquals(1.0, sink.snapshot().lp.nodePasses.sum)
            assertTrue(sink.snapshot().lp.overheadOps.sum > 0.0)
        }
    }

    @Test
    fun `branch selection spends the shared LP work allowance`() {
        val problem = boundedLpEngineProblem()
        val hints = LpHints(problem.numIntVars, 0)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true), solveBudgetMillis = 1L),
            SolveStatsSink("branch-guidance-work")).use { engine ->
            engine.noteNodeOverhead(4_999L)
            assertFalse(engine.lpWorkAllowanceSpent())

            engine.lpBranchPick(PropagationSession(problem), hints)

            assertTrue(engine.lpWorkAllowanceSpent())
        }
    }

    @Test
    fun `value only points leave the variable ranking allowance available`() {
        val problem = boundedLpEngineProblem()
        val hints = LpHints(problem.numIntVars, 0)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(problem.numIntVars) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true), solveBudgetMillis = 1L),
            SolveStatsSink("component-value-work")).use { engine ->
            val session = PropagationSession(problem)
            val relaxation = assertNotNull(engine.lpRelaxer).build(session)
            hints.recordComponentValues(relaxation, DoubleArray(relaxation.model.n))
            engine.noteNodeOverhead(4_999L)

            engine.lpBranchPick(session, hints)

            assertFalse(engine.lpWorkAllowanceSpent())
        }
    }

    private fun independentCycles() = Problem(
        0, 32, Array(32) { IntDomain(0, 5) },
        (0 until 2).flatMap { block ->
            (0 until 64).map { row ->
                val variable = row % 16
                Linear(intArrayOf(1, 1), intArrayOf(16 * block + variable, 16 * block + (variable + 1) % 16),
                    LinearOp.GE, 1)
            }
        },
    )

    @Test
    fun `admitted numerical components reuse untouched children to prune without root guidance`() {
        val problem = independentCycles()
        val factory = RecordingLpEngineFactory()
        val sink = SolveStatsSink("automatic-numerical-reuse")
        var offeredWork = 1L
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(32) { 1L }),
            BacktrackParams(lpPlan = LpPlan(bounding = true,
                probe = false, cuts = false, rootCutHarvest = false), lpConfig = null,
                nodeBudget = NodeBudget(10_000L), cancellation = ExecutionControl.after(1.hours)).lpParams(),
            sink, LpSolveContext(factory),
            nodeWorkAllowance = { offeredWork }).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            offeredWork = 1_000_000L
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            val before = sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes
            shared.push(SearchDecision.IntAtLeast(0, 1L))

            val pruned = engine.pruneNode(cp.session, 16.0, -1, true)

            assertTrue(pruned)
            val after = sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes
            assertEquals(1L, checkNotNull(after?.get("SOLVED")) - checkNotNull(before?.get("SOLVED")))
            assertEquals(1L, checkNotNull(after["REUSED"]) - checkNotNull(before["REUSED"]))
            assertNull(engine.rootRoundingWarmStart)
            assertNull(engine.rootPrimalTargets)
            assertEquals(1L, sink.snapshot().lp.phases["COMPONENT_ADMISSION_NODE"]?.outcomes?.get("ADMITTED"))
        }
    }

    private val startupOpsPerNode = 20_000L
    private val startupOrdinaryCapacity = startupOpsPerNode * LpEffortLadder.DEFAULT_WARMUP

    @Test
    fun `an initially funded unfinished root can exhaust its startup credit`() {
        withUnfinishedRetainedRoot(0L) { engine, session, sink, rootCost ->
            assertTrue(rootCost < startupOrdinaryCapacity)
            engine.noteNodeOverhead(2_000_000L)
            assertFalse(engine.pruneNode(session, 1000.0, -1, true))
            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)

            assertFalse(engine.pruneNode(session, 1000.0, -1, true))

            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)
        }
    }

    @Test
    fun `ordinary credit can resume after the retained startup bucket runs out`() {
        withUnfinishedRetainedRoot(1_300_000L) { engine, session, sink, rootCost ->
            assertTrue(rootCost > startupOrdinaryCapacity + startupOpsPerNode)
            assertFalse(engine.pruneNode(session, 1000.0, -1, true))
            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)
            engine.hasComponentHintIncumbent = { true }
            val rootDebtChecks = ((rootCost - startupOrdinaryCapacity) / startupOpsPerNode + 3).toInt()

            repeat(rootDebtChecks) { engine.pruneNode(session, 1000.0, -1, true) }

            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)
            repeat(320) { engine.pruneNode(session, 1000.0, -1, true) }
            assertTrue(sink.snapshot().lp.nodePasses.sum >= 3.0)
        }
    }

    @Test
    fun `cheap late startup work can fund several retained consultations`() {
        withUnfinishedRetainedRoot(0L, childCharge = 0L) { engine, session, sink, rootCost ->
            assertTrue(rootCost < startupOrdinaryCapacity)
            engine.noteNodeOverhead(2_000_000L)
            assertFalse(engine.pruneNode(session, 1000.0, -1, true))
            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)

            repeat(4) { engine.pruneNode(session, 1000.0, -1, true) }

            assertTrue(sink.snapshot().lp.nodePasses.sum > 2.0)
        }
    }

    @Test
    fun `a late retained solve receives only its remaining startup work`() {
        var queryStart = 0L
        var recordedPreparation = false
        var largestChildAllowance = 0L
        withUnfinishedRetainedRoot(
            0L, childCharge = 0L,
            beforeChildAllowance = { engine ->
                if (!recordedPreparation) {
                    recordedPreparation = true
                    val used = engine.totalSolveWork() - queryStart
                    engine.noteNodeOverhead(componentReusePreparationWork(null) - used - 1L)
                }
            },
            observeChildLimit = { largestChildAllowance = maxOf(largestChildAllowance, it) },
        ) { engine, session, _, _ ->
            engine.noteNodeOverhead(2_000_000L)
            queryStart = engine.totalSolveWork()

            assertFalse(engine.pruneNode(session, 1000.0, -1, true))

            assertTrue(recordedPreparation)
            assertTrue(largestChildAllowance <= 1L)
        }
    }

    private fun withUnfinishedRetainedRoot(
        rootCharge: Long,
        childCharge: Long = 5_000_000L,
        beforeChildAllowance: (LpEngine) -> Unit = {},
        observeChildLimit: (Long) -> Unit = {},
        exercise: (LpEngine, PropagationSession, SolveStatsSink, Long) -> Unit,
    ) {
        val problem = independentCycles()
        val sink = SolveStatsSink("initial-retained-continuation")
        var rootQuery = true
        var addRootCharge = true
        var addChildCharge = true
        lateinit var engine: LpEngine
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(model, cancellation, refactorUpdateLimit,
                    iterationLimit, workLimit, trackDegeneracy, pricing)
                return object : PersistentLpSolver by delegate {
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                        if (rootQuery) return delegate.resolveBounds(LpFloatAllowance(1L, 0))
                        observeChildLimit(allowance?.work?.takeIf { it > 0L } ?: Long.MAX_VALUE)
                        if (addChildCharge) {
                            addChildCharge = false
                            engine.noteNodeOverhead(childCharge)
                        }
                        return delegate.resolveBounds(allowance)
                    }
                }
            }
        }
        val params = LpParams(
            lpPlan = LpPlan(bounding = true, probe = false, cuts = false,
                rootCutHarvest = false, boundMaxOpsPerNode = startupOpsPerNode),
        ).withComponentReuseWorkHorizon(100_000_000L)
        engine = LpEngine(problem, LinearObjective(intCoefficients = LongArray(32) { 1L }), params, sink,
            LpSolveContext(factory, numericalDeductions = true), nodeWorkAllowance = {
                if (addRootCharge) {
                    addRootCharge = false
                    engine.noteNodeOverhead(rootCharge)
                }
                if (!rootQuery) beforeChildAllowance(engine)
                1_000_000L
            })
        engine.use {
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            val before = engine.totalSolveWork()
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            val rootCost = engine.totalSolveWork() - before
            assertNotNull(engine.propagator.componentOwnerIdentity)
            assertEquals(1.0, sink.snapshot().lp.nodePasses.sum)
            rootQuery = false
            shared.push(SearchDecision.IntAtLeast(0, 1L))
            exercise(engine, cp.session, sink, rootCost)
        }
    }

    @Test
    fun `an overdrawn retained root with a basis funds a child during ordinary credit debt`() {
        val problem = independentCycles()
        val sink = SolveStatsSink("overdrawn-solved-root")
        val params = LpParams(
            lpPlan = LpPlan(bounding = true, probe = false, cuts = false,
                rootCutHarvest = false, boundMaxOpsPerNode = 1L),
        ).withComponentReuseWorkHorizon(100_000_000L)
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(32) { 1L }), params, sink,
            LpSolveContext(ProductionLpEngineFactory, numericalDeductions = true),
            nodeWorkAllowance = { 1_000_000L }).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            assertNotNull(engine.propagator.componentOwnerIdentity)
            assertEquals(1.0, sink.snapshot().lp.nodePasses.sum)
            shared.push(SearchDecision.IntAtLeast(0, 1L))

            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))

            assertEquals(2.0, sink.snapshot().lp.nodePasses.sum)
        }
    }

    @Test
    fun `a completed retained root reopens when its consultation inputs change`() {
        for (acceptedIncumbent in listOf(false, true)) {
            withSettledRetainedRoot { engine, session, sink ->
                val cutoff = if (acceptedIncumbent) 1000.0 else 999.0
                engine.hasComponentHintIncumbent = { acceptedIncumbent }

                assertFalse(engine.pruneNode(session, cutoff, -1, true))

                assertEquals(2.0, sink.snapshot().lp.solves.sum)
            }
        }
    }

    @Test
    fun `the same expensive root owner defers another cheap settled consultation`() {
        withSettledRetainedRoot { engine, session, sink ->
            val owner = engine.propagator.componentOwnerIdentity
            assertFalse(engine.pruneNode(session, 999.0, -1, true))
            assertEquals(2.0, sink.snapshot().lp.solves.sum)
            assertSame(owner, engine.propagator.componentOwnerIdentity)

            repeat(5) { engine.pruneNode(session, 999.0, -1, true) }

            assertEquals(2.0, sink.snapshot().lp.solves.sum)
        }
    }

    @Test
    fun `a cheap retained root defers after a second identical consultation`() {
        withSettledRetainedRoot(expensive = false) { engine, session, sink ->
            assertFalse(engine.pruneNode(session, 1000.0, -1, true))
            assertEquals(2.0, sink.snapshot().lp.solves.sum)

            assertFalse(engine.pruneNode(session, 1000.0, -1, true))

            assertEquals(2.0, sink.snapshot().lp.solves.sum)
        }
    }

    private fun withSettledRetainedRoot(
        expensive: Boolean = true,
        exercise: (LpEngine, PropagationSession, SolveStatsSink) -> Unit,
    ) {
        val problem = independentCycles()
        val sink = SolveStatsSink("repeated-expensive-root")
        val params = LpParams(
            lpPlan = LpPlan(bounding = true, probe = false, cuts = false,
                rootCutHarvest = false, boundMaxOpsPerNode = startupOpsPerNode),
        ).withComponentReuseWorkHorizon(100_000_000L)
        val objective = LinearObjective(intCoefficients = LongArray(32) { 1L })
        var chargeRoot = expensive
        lateinit var engine: LpEngine
        engine = LpEngine(
            problem, objective, params, sink, LpSolveContext(ProductionLpEngineFactory, numericalDeductions = true),
            nodeWorkAllowance = {
                if (chargeRoot) {
                    chargeRoot = false
                    engine.noteNodeOverhead(startupOrdinaryCapacity + startupOpsPerNode)
                }
                1_000_000L
            },
        )
        engine.use {
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            assertNotNull(engine.propagator.componentOwnerIdentity)
            assertEquals(1.0, sink.snapshot().lp.solves.sum)
            if (expensive) {
                val rootDebt = engine.totalSolveWork() - startupOrdinaryCapacity
                repeat((rootDebt / startupOpsPerNode + 2).toInt()) { engine.pruneNode(cp.session, 1000.0, -1, true) }
                assertEquals(1.0, sink.snapshot().lp.solves.sum)
            }
            exercise(engine, cp.session, sink)
        }
    }

    @Test
    fun `linear bound should release branch costs when first read after a backtrack`() {
        val problem = Problem(2, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val session = PropagationSession(problem)
        session.pinBool(0, true)
        session.pinBool(1, true)
        session.popToLevel(1)

        val rootPruned = LpEngine(problem,
            LinearObjective(boolWeights = longArrayOf(5, 2), intCoefficients = longArrayOf(1)),
            LpParams(), SolveStatsSink("late-linear-bound")).use { engine ->
            assertTrue(engine.pruneNode(session, 4.0, -1, true))
            session.popToLevel(0)
            engine.pruneNode(session, 4.0, -1, true)
        }

        assertFalse(rootPruned)
    }

    @Test
    fun `a restored root refreshes expired preferences without another lp query`() {
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(4, 5), LinearOp.GE, 1),
        )).bake()
        val objective = LinearObjective(intCoefficients = LongArray(6) { 2L })
        val factory = RecordingLpEngineFactory()
        LpEngine(problem, objective,
            LpParams(lpPlan = LpPlan(bounding = true, probe = true, componentOwnership = true,
                rootCutHarvest = false)), SolveStatsSink("refreshed-root-preferences"),
            LpSolveContext(factory)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())
            assertTrue(engine.retainRootPrimalTargets(ExecutionControl.Never))
            engine.rootRoundingWarmStart = null
            val expired = assertNotNull(engine.rootPrimalTargets)
            shared.push(SearchDecision.IntAtLeast(0, 1L))
            shared.restart()
            engine.clearRootPrimalTargets()
            val queries = factory.floatAllowances.size
            val before = engine.totalSolveWork()

            val refreshed = engine.refreshRootPrimalTargets(cp.session, ExecutionControl.Never)

            assertTrue(refreshed)
            assertFalse(expired === engine.rootPrimalTargets)
            assertNull(engine.rootRoundingWarmStart)
            assertEquals(queries, factory.floatAllowances.size)
            assertTrue(engine.totalSolveWork() > before)
        }
    }

    @Test
    fun `root preference refresh declines live search restrictions`() {
        val problem = boundedLpEngineProblem().bake()
        val factory = RecordingLpEngineFactory()
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, probe = true, componentOwnership = true,
                rootCutHarvest = false)), SolveStatsSink("nested-root-preference-refresh"),
            LpSolveContext(factory)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())
            engine.rootRoundingWarmStart = null
            shared.push(SearchDecision.IntAtLeast(0, 1L))
            val before = engine.totalSolveWork()
            val queries = factory.floatAllowances.size

            val refreshed = engine.refreshRootPrimalTargets(cp.session, ExecutionControl.Never)

            assertFalse(refreshed)
            assertNull(engine.rootPrimalTargets)
            assertEquals(before, engine.totalSolveWork())
            assertEquals(queries, factory.floatAllowances.size)
        }
    }

    @Test
    fun `cancelled root preference refresh withholds a new guide`() {
        val problem = boundedLpEngineProblem().bake()
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, probe = true, componentOwnership = true,
                rootCutHarvest = false)), SolveStatsSink("cancelled-root-preference-refresh")).use { engine ->
            val session = PropagationSession(problem)
            val before = engine.totalSolveWork()

            val refreshed = engine.refreshRootPrimalTargets(session, ExecutionControl { true })

            assertFalse(refreshed)
            assertNull(engine.rootPrimalTargets)
            assertEquals(before, engine.totalSolveWork())
        }
    }

    @Test
    fun `deferring node simplex preserves combinatorial objective pruning`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 2)), emptyList())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val session = PropagationSession(problem)
        LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink("deferred-simplex-objective-bound")).use { engine ->

            val pruned = engine.pruneNode(session, 1.0, -1, true, deferSimplex = true)

            assertTrue(pruned)
        }
    }

    @Test
    fun `a held cutoff row leaves the objective cutoff it refutes to propagation`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(1, 2)), emptyList())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val session = PropagationSession(problem)
        LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true)),
            SolveStatsSink("held-cutoff-row")).use { engine ->
            engine.heldObjectiveCutoff = 1.0

            val pruned = engine.pruneNode(session, 1.0, -1, true, deferSimplex = true)

            assertFalse(pruned)
        }
    }

    @Test
    fun `numerical root preparation finishes before the bounded root query`() {
        val sink = SolveStatsSink("paid-numerical-root-preparation")
        LpEngine(boundedLpEngineProblem().bake(), LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)), sink).use { engine ->
            assertTrue(engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never))
            val prepared = assertNotNull(engine.propagator.metrics)
            val paid = prepared.preparationWork
            val query = ExecutionControl { engine.propagator.metrics?.preparationSuccesses == 0L }

            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList(), query)

            assertTrue(paid > 0L)
            assertEquals(3.0, bound)
            assertEquals(paid, assertNotNull(engine.propagator.metrics).preparationWork)
            assertEquals(1L, sink.snapshot().lp.phases["ROOT_NUMERICAL_PREPARATION_ROOT"]?.outcomes?.get("READY"))
        }
    }

    @Test
    fun `paused root layout preparation retains charged construction`() {
        val problem = boundedLpEngineProblem().bake()
        val sink = SolveStatsSink("paused-root-layout")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)), sink,
            projections = FactorProjectionProviders.Default.prepare(problem)).use { engine ->
            val before = engine.totalSolveWork()

            val readyInFirstSlice = engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl {
                engine.totalSolveWork() > before
            })
            val paid = engine.totalSolveWork()
            val prepared = sink.snapshot().lp.phases["TEMPLATE_PREPARATION_NODE"]?.calls
            val ready = engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never)
            val imported = sink.snapshot().lp.phases["TEMPLATE_ASSEMBLY_NODE"]?.outcomes?.get("EXACT_BOUND_OBJECTS")
            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertFalse(readyInFirstSlice)
            assertTrue(paid > before)
            assertTrue(ready)
            assertNotNull(prepared)
            assertEquals(prepared, sink.snapshot().lp.phases["TEMPLATE_PREPARATION_NODE"]?.calls)
            assertNotNull(imported)
            assertEquals(imported,
                sink.snapshot().lp.phases["TEMPLATE_ASSEMBLY_NODE"]?.outcomes?.get("EXACT_BOUND_OBJECTS"))
            assertEquals(3.0, bound)
        }
    }

    @Test
    fun `invocation boundaries pause root layout without cancelling its lifetime`() {
        val problem = boundedLpEngineProblem().bake()
        val sink = SolveStatsSink("root-layout-invocation-boundary")
        var current: LpEngine? = null
        var sliceStart = Long.MAX_VALUE
        val invocation = ExecutionControl { (current?.totalSolveWork() ?: 0L) > sliceStart }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), cancellation = invocation), sink,
            projections = FactorProjectionProviders.Default.prepare(problem)).use { engine ->
            current = engine
            val before = engine.totalSolveWork()
            sliceStart = before

            val readyInFirstSlice = engine.prepareRootLayout(ExecutionControl.Never, invocation)
            val paid = engine.totalSolveWork()
            sliceStart = Long.MAX_VALUE
            val ready = engine.prepareRootLayout(ExecutionControl.Never, invocation)
            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertFalse(readyInFirstSlice)
            assertTrue(paid > before)
            assertTrue(ready)
            assertEquals(3.0, bound)
            assertNull(sink.snapshot().lp.phases["ROOT_LAYOUT_PREPARATION_ROOT"]?.outcomes?.get("CANCELLED"))
        }
    }

    @Test
    fun `containing cancellation retires a paused root layout`() {
        var cancelled = false
        val lifetime = ExecutionControl { cancelled }
        val sink = SolveStatsSink("cancelled-root-layout")
        LpEngine(boundedLpEngineProblem(), LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)), sink).use { engine ->
            val before = engine.totalSolveWork()
            assertFalse(engine.prepareRootLayout(lifetime, ExecutionControl { engine.totalSolveWork() > before }))
            val paid = engine.totalSolveWork()
            cancelled = true

            engine.prepareRootLayout(lifetime, ExecutionControl.Never)
            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList(), lifetime)

            assertTrue(bound.isNaN())
            assertTrue(engine.totalSolveWork() >= paid)
            assertEquals(1L, sink.snapshot().lp.phases["ROOT_LAYOUT_PREPARATION_ROOT"]?.outcomes?.get("CANCELLED"))
        }
    }

    @Test
    fun `root layout resumption does not renew spent construction work`() {
        LpEngine(boundedLpEngineProblem(), LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true, rootMaxWork = 1L,
                probe = false, rootCutHarvest = false)), SolveStatsSink("spent-root-layout")).use { engine ->
            engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never)
            val spent = engine.totalSolveWork()

            engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never)
            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertTrue(spent > 0L)
            assertEquals(spent, engine.totalSolveWork())
            assertTrue(bound.isNaN())
        }
    }

    @Test
    fun `root query cancellation preserves completed preparation for node queries`() {
        val problem = boundedLpEngineProblem().bake()
        val sink = SolveStatsSink("retained-root-preparation")
        var rootPolls = 0
        val rootToken = ExecutionControl { rootPolls++ > 0 }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)), sink,
            projections = FactorProjectionProviders.Default.prepare(problem)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            SearchSession(listOf(cp, engine.propagator)).initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)

            val root = engine.rootLpRelaxationBound(relaxer, emptyList(), rootToken,
                preparationCancellation = ExecutionControl.Never)
            val prepared = sink.snapshot().lp.phases["TEMPLATE_PREPARATION_NODE"]?.calls ?: 0L
            val node = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val bound = assertNotNull(engine.solveNode(node.model, null, ExecutionControl.Never)?.second).objective

            assertTrue(root.isNaN())
            assertTrue(prepared > 0L)
            assertEquals(prepared, sink.snapshot().lp.phases["TEMPLATE_PREPARATION_NODE"]?.calls)
            assertEquals(3.0, bound)
        }
    }

    @Test
    fun `source root bounds exclude live search restrictions`() {
        val problem = boundedLpEngineProblem()
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)),
            SolveStatsSink("unconditional-source-root")).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            assertTrue(engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never))
            shared.push(SearchDecision.IntAtLeast(0, 1L))

            val root = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())
            val child = assertNotNull(engine.nodeRelaxation(assertNotNull(engine.lpRelaxer), cp.session))
            val childBound = assertNotNull(engine.solveNode(child.model, null,
                ExecutionControl.Never)?.second).objective

            assertEquals(3.0, root)
            assertEquals(4.0, childBound)
        }
    }

    @Test
    fun `source root bounds accept noncompact exact rows`() {
        val coefficient = BigFraction.ofLong(Long.MAX_VALUE) + BigFraction.ONE
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) }, (0 until 2).map { block ->
            ExactLinear.of(intArrayOf(Term.ofIntVar(2 * block), Term.ofIntVar(2 * block + 1)),
                listOf(coefficient, coefficient + BigFraction.ONE), LinearOp.GE, coefficient)
        })
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(4) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)),
            SolveStatsSink("noncompact-source-root")).use { engine ->

            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertTrue(bound in 1.0..2.0)
        }
    }

    @Test
    fun `retained layouts accept noncompact exact source rows`() {
        val coefficient = BigFraction.ofLong(Long.MAX_VALUE) + BigFraction.ONE
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 1) }, (0 until 2).map { block ->
            ExactLinear.of(intArrayOf(Term.ofIntVar(2 * block), Term.ofIntVar(2 * block + 1)),
                listOf(coefficient, coefficient + BigFraction.ONE), LinearOp.GE, coefficient)
        })
        val objective = LinearObjective(intCoefficients = LongArray(4) { 1L })
        assertNotNull(CpToLpRelaxation(problem, objective).build(RootDomains(problem)).model.doubleView)
        LpEngine(problem, objective,
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)),
            SolveStatsSink("exact-retained-layout")).use { engine ->

            val relaxation = engine.nodeRelaxation(assertNotNull(engine.lpRelaxer), PropagationSession(problem))

            assertNotNull(assertNotNull(relaxation).model.exactState)
        }
    }

    @Test
    fun `default consumers should earn selective preparation from completed LP builds`() {
        val problem = boundedLpEngineProblem().bake()
        val objective = LinearObjective(intCoefficients = LongArray(3) { 2L })
        val projections = FactorProjectionProviders.Default.prepare(problem)
        val sink = SolveStatsSink("default-earned-preparation")

        repeat(32) {
            LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true)), sink,
                projections = projections).use { engine ->
                assertEquals(3.0, engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList()))
            }
        }

        val phases = sink.snapshot().lp.phases
        assertTrue(phases.filterKeys { it.startsWith("TEMPLATE_FUNDING_") }.values.sumOf { it.calls } > 0L)
        assertTrue(phases.filterKeys { it.startsWith("TEMPLATE_PREPARATION_") }.values.sumOf {
            it.outcomes["FACTORS_REUSED"] ?: 0L
        } > 0L)
    }

    @Test
    fun `cancelled template preparation charges the containing LP allowance`() {
        val problem = boundedLpEngineProblem().bake()
        var work = 0L
        val token = object : ExecutionControl() {
            private val meter = WorkMeter { work += it }
            override fun isCancelled(): Boolean = work >= 3L
            override val accounting: WorkMeter get() = meter
        }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true), cancellation = token),
            SolveStatsSink("cancelled-template-charge"),
            projections = FactorProjectionProviders.Default.prepare(problem),
            eagerSourcePreparation = true).use { engine ->
            val before = engine.totalSolveWork()
            work = 0L

            assertFailsWith<LpAssemblyCancelled> {
                assertNotNull(engine.lpRelaxer).build(RootDomains(problem), cancellation = token)
            }

            assertTrue(work >= 3L)
            assertEquals(work, engine.totalSolveWork() - before)
        }
    }

    @Test
    fun `cancelled admission lookup charges the containing LP allowance`() {
        val problem = boundedLpEngineProblem().bake()
        var work = 0L
        val token = object : ExecutionControl() {
            private val meter = WorkMeter { work += it }
            override fun isCancelled(): Boolean = work >= 1L
            override val accounting: WorkMeter get() = meter
        }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, sourcePreparation = LpSourcePreparation.ADMITTED),
                cancellation = token),
            SolveStatsSink("cancelled-admission-charge"),
            projections = FactorProjectionProviders.Default.prepare(problem)).use { engine ->
            val before = engine.totalSolveWork()
            work = 0L

            assertFailsWith<LpAssemblyCancelled> {
                assertNotNull(engine.lpRelaxer).build(RootDomains(problem), cancellation = token)
            }

            assertTrue(work >= 1L)
            assertEquals(work, engine.totalSolveWork() - before)
        }
    }

    @Test
    fun `retained root layouts adopt propagated source bounds`() {
        val source = boundedLpEngineProblem()
        val problem = source.withFactors(source.factors +
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1))
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)),
            SolveStatsSink("root-layout-propagation")).use { engine ->

            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertEquals(4.0, bound)
        }
    }

    @Test
    fun `root query observations distinguish work cancellation and checked bounds`() {
        val cases = listOf(
            Triple(0L, false, "NO_INITIAL_WORK"),
            Triple(100_000L, true, "CANCELLED_INITIAL"),
            Triple(100_000L, false, "BOUND"),
        )
        for ((grant, cancelled, outcome) in cases) {
            val sink = SolveStatsSink("root-query-admission")
            LpEngine(boundedLpEngineProblem(), LinearObjective(intCoefficients = LongArray(3) { 2L }),
                LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                    probe = false, rootCutHarvest = false)), sink,
                nodeWorkAllowance = { grant }).use { engine ->

                val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList(),
                    ExecutionControl { cancelled })

                if (outcome == "BOUND") assertEquals(3.0, bound) else assertTrue(bound.isNaN())
                assertEquals(1L, sink.snapshot().lp.phases["ROOT_QUERY_ROOT"]?.outcomes?.get("COMPONENT_$outcome"))
            }
        }
    }

    @Test
    fun `complete component node deductions honor the injected proof policy`() {
        for (accepted in listOf(false, true)) {
            val problem = Problem(0, 4, Array(4) { IntDomain(0, 5) }, listOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
            ))
            val sink = SolveStatsSink("complete-component-policy")
            val context = LpSolveContext(certificationPolicy = LpCertificationPolicy { _, success ->
                accepted && success
            })

            val pruned = LpEngine(problem,
                LinearObjective(intCoefficients = LongArray(4) { 1L }, constant = 7L),
                LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                    probe = false, rootCutHarvest = false)), sink, context).use { engine ->
                engine.pruneNode(PropagationSession(problem), 8.0, -1, true)
            }

            assertEquals(accepted, pruned)
            assertEquals(1L, sink.snapshot().lp.phases["NODE_DEDUCTION_NODE"]?.outcomes?.get("COMPONENT_COMPLETE"))
        }
    }

    @Test
    fun `ordinary component roots yield checked partial bounds after their adaptive query`() {
        val problem = Problem(0, 120, Array(120) { IntDomain(0, 1) }, (0 until 120).map { variable ->
            val next = (variable / 60) * 60 + (variable + 1) % 60
            Linear(intArrayOf(1, 1), intArrayOf(variable, next), LinearOp.GE, 1)
        })
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(120) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), solveBudgetMillis = 30_000L),
            SolveStatsSink("ordinary-root-query-quantum")).use { engine ->
            engine.observeNodeWork(reachedOptimum = true, degenerateColumns = 0, columns = 1, rows = 1)

            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

            assertTrue(bound > 0.0 && bound <= 60.0)
            assertEquals(LpFloatTermination.WORK, engine.propagator.floatTermination)
            assertFalse(engine.propagator.floatPaused)
        }
    }

    @Test
    fun `fixed root installation completes under its preparation token after slice expiry`() {
        val problem = boundedLpEngineProblem().bake()
        val factory = RecordingLpEngineFactory()
        var sliceStopped = false
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), cancellation = ExecutionControl { sliceStopped },
                solveBudgetMillis = 30_000L),
            SolveStatsSink("root-installation-token"), LpSolveContext(factory)).use { engine ->
            val base = assertNotNull(engine.lpRelaxer).build(RootDomains(problem))
            sliceStopped = true
            val installed = assertNotNull(engine.cpAdapter.sourceRootRelaxation(base, ExecutionControl.Never))
            assertTrue(engine.propagator.prepare(ExecutionControl.Never, 100_000L))
            val prepared = factory.calls.size
            assertTrue(prepared > 0)
            sliceStopped = false

            val result = assertNotNull(engine.solveNode(installed.model, null, ExecutionControl.Never)?.second)

            assertEquals(3.0, result.objective)
            assertEquals(prepared, factory.calls.size)
        }
    }

    @Test
    fun `ordinary component roots honor an empty cut selection from a nonempty pool`() {
        val problem = boundedLpEngineProblem()
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), solveBudgetMillis = 30_000L),
            SolveStatsSink("ordinary-root-cut-selection")).use { engine ->
            val relaxer = assertNotNull(engine.lpRelaxer)
            val base = relaxer.build(PropagationSession(problem))
            val cut = engine.dualSimplex(base.model, ExecutionControl.Never).use { simplex ->
                assertNotNull(simplex.solve())
                simplex.tableauCuts(TableauCutRequest(8, 0)).gomory.first()
            }
            assertTrue(engine.cutPool.add(cut, base))
            assertEquals(1, engine.lpGlobalCuts.size)
            assertEquals(4.0, engine.rootLpRelaxationBound(relaxer, engine.lpGlobalCuts))

            val bound = engine.rootLpRelaxationBound(relaxer, emptyList())

            assertEquals(3.0, bound)
        }
    }

    @Test
    fun `ordinary component roots retain global cuts for later node queries`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3),
            Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.LE, 3),
        ))
        val factory = RecordingLpEngineFactory()
        val sink = SolveStatsSink("ordinary-root-cuts")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(4) { -1L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), solveBudgetMillis = 30_000L),
            sink, LpSolveContext(factory)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            SearchSession(listOf(cp, engine.propagator)).initialize()
            val relaxer = assertNotNull(engine.lpRelaxer)
            val base = relaxer.build(cp.session)
            val cut = engine.dualSimplex(base.model, ExecutionControl.Never).use { simplex ->
                assertNotNull(simplex.solve())
                simplex.tableauCuts(TableauCutRequest(8, 0)).gomory.first()
            }
            assertTrue(engine.cutPool.add(cut, base))
            assertEquals(1, engine.lpGlobalCuts.size)

            val bound = engine.rootLpRelaxationBound(relaxer, engine.lpGlobalCuts)
            val constructed = factory.calls.size
            val pruned = engine.pruneNode(cp.session, -1.0, -1, true)

            assertEquals(-2.0, bound)
            assertFalse(pruned)
            assertEquals(constructed, factory.calls.size)
            assertEquals(2L, sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes?.get("REUSED"))
        }
    }

    @Test
    fun `an ordinary component root solves only the child narrowed by a later decision`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
        ))
        val factory = RecordingLpEngineFactory()
        val sink = SolveStatsSink("ordinary-root-child")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(4) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), solveBudgetMillis = 30_000L),
            sink, LpSolveContext(factory)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            val shared = SearchSession(listOf(cp, engine.propagator))
            shared.initialize()
            assertEquals(2.0, engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList()))
            val constructed = factory.calls.size
            shared.push(SearchDecision.IntAtLeast(0, 1L))

            val pruned = engine.pruneNode(cp.session, 4.0, -1, true)

            assertFalse(pruned)
            assertEquals(constructed, factory.calls.size)
            val outcomes = sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes
            assertEquals(1L, outcomes?.get("SOLVED"))
            assertEquals(1L, outcomes?.get("REUSED"))
        }
    }

    @Test
    fun `ordinary component roots retain their owners for later node queries`() {
        val problem = Problem(0, 4, Array(4) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
        ))
        val factory = RecordingLpEngineFactory()
        val sink = SolveStatsSink("ordinary-root-owner")
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(4) { 1L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), solveBudgetMillis = 30_000L),
            sink, LpSolveContext(factory)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.cpAdapter.attach(cp.session, feasibility = false)
            SearchSession(listOf(cp, engine.propagator)).initialize()
            val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())
            val constructed = factory.calls.size

            val pruned = engine.pruneNode(cp.session, 3.0, -1, true)

            assertEquals(2.0, bound)
            assertFalse(pruned)
            assertEquals(constructed, factory.calls.size)
            assertEquals(2L, sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes?.get("REUSED"))
            assertEquals(Int.MAX_VALUE, engine.params.lpPlan.boundMaxDepth)
            assertFalse(engine.sparseTrialActive)
        }
    }

    @Test
    fun `partial component root bounds honor the injected proof policy`() {
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(4, 5), LinearOp.GE, 1),
        ))
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? =
                        delegate.resolveBounds(if (model.m == 2) LpFloatAllowance(1L, 0) else allowance)
                }
            }
        }
        for (allowed in listOf(emptySet(), setOf(LpCertifier.INTEGER), setOf(LpCertifier.RATIONAL))) {
            val sink = SolveStatsSink("partial-component-root-policy")
            val context = LpSolveContext(factory, LpCertificationPolicy { certifier, success ->
                success && certifier in allowed
            })
            LpEngine(problem, LinearObjective(intCoefficients = LongArray(6) { 1L }, constant = 7L),
                LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                    probe = false, rootCutHarvest = false)), sink, context).use { engine ->

                val bound = engine.rootLpRelaxationBound(assertNotNull(engine.lpRelaxer), emptyList())

                if (allowed.isNotEmpty()) assertEquals(9.0, bound) else assertTrue(bound.isNaN())
                assertEquals(LpFloatTermination.WORK, engine.propagator.floatTermination)
                assertFalse(engine.propagator.floatPaused)
                if (allowed.isNotEmpty()) {
                    assertEquals(1L,
                        sink.snapshot().lp.phases["ROOT_QUERY_ROOT"]?.outcomes?.get("COMPONENT_PARTIAL_BOUND"))
                }
            }
        }
    }

    @Test
    fun `ordinary node pruning consumes a checked partial component bound`() {
        val problem = Problem(0, 6, Array(6) { IntDomain(0, 5) }, listOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(4, 5), LinearOp.GE, 1),
        ))
        val sink = SolveStatsSink("partial-component-prune")
        val factory = object : LpEngineFactory by ProductionLpEngineFactory {
            override fun newPersistentSolver(
                model: LpModel, cancellation: ExecutionControl, refactorUpdateLimit: Int,
                iterationLimit: Int, workLimit: Long, trackDegeneracy: Boolean, pricing: LpPricingOptions,
            ): PersistentLpSolver {
                val delegate = ProductionLpEngineFactory.newPersistentSolver(
                    model, cancellation, refactorUpdateLimit, iterationLimit, workLimit, trackDegeneracy, pricing,
                )
                return object : PersistentLpSolver by delegate {
                    override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? =
                        delegate.resolveBounds(if (model.m == 2) LpFloatAllowance(1L, 0) else allowance)
                }
            }
        }

        val pruned = LpEngine(problem, LinearObjective(intCoefficients = LongArray(6) { 1L }, constant = 7L),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)), sink, LpSolveContext(factory)).use { engine ->
            engine.pruneNode(PropagationSession(problem), 8.0, -1, true).also {
                assertEquals(LpFloatTermination.WORK, engine.propagator.floatTermination)
            }
        }

        assertTrue(pruned)
        assertEquals(1.0, sink.snapshot().lp.pruned.sum)
        assertEquals(3L, sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes?.get("SOLVED"))
    }

    @Test
    fun `root pruning retains complete useful element property groups`() {
        val problem = Problem(
            0, 4, arrayOf(IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 9)),
            arrayOf(
                Element(0, 1, longArrayOf(0, 1, 0), false, 0),
                Element(0, 2, longArrayOf(1, 0, 1), false, 0),
                Element(0, 3, longArrayOf(8, 9, 8), false, 0),
            ),
        )
        LpEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(0, 1, 1, 0)),
            LpParams(lpConfig = LpConfig.AUTO), SolveStatsSink("groups"),
        ).use { engine ->
            engine.pruneIneffectiveHulls(ExecutionControl.Never)

            val relaxation = assertNotNull(engine.lpRelaxer).build(PropagationSession(problem))
            assertEquals(setOf(0, 1, 2), relaxation.hullFactorIds.toSet())
        }
    }

    @Test
    fun `fixed fractional real leaf should retain its exact contradiction`() {
        val problem = Problem(
            0,
            0,
            emptyArray(),
            arrayOf(
                Linear(
                    intArrayOf(),
                    doubleArrayOf(),
                    intArrayOf(0),
                    doubleArrayOf(0.1),
                    LinearOp.EQ,
                    0.010000000000000002,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.1),
            realUpper = doubleArrayOf(0.1),
        )
        val sink = SolveStatsSink(backend = "fractional-leaf")
        val session = PropagationSession(problem)

        LpEngine(
            problem,
            LinearObjective(),
            LpParams(lpPlan = LpPlan(bounding = true, realResidual = true)),
            sink,
        ).use { engine ->
            val relaxation = assertNotNull(engine.nodeRelaxation(assertNotNull(engine.lpRelaxer), session))
            assertNotNull(relaxation.model.exactState)
            val result = engine.leafCertify(session)

            assertEquals(LpVerdict.INFEASIBLE, result.verdict, "LP evidence: ${sink.snapshot().lp}")
        }
    }

    @Test
    fun `a leaf whose relaxation assembly is cancelled should be indeterminate`() {
        val problem = Problem(0, 0, emptyArray(), arrayOf<Factor>(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, 0.0),
        ), numRealVars = 2, realLower = DoubleArray(2), realUpper = DoubleArray(2) { 1.0 })
        val params = LpParams(lpPlan = LpPlan(bounding = true, realResidual = true),
            cancellation = ExecutionControl { true })

        val leaf = LpEngine(problem, LinearObjective(), params, SolveStatsSink(backend = "cancelled-leaf")).use {
            it.leafCertify(PropagationSession(problem))
        }

        assertEquals(LpVerdict.INDETERMINATE, leaf.verdict)
    }
}

internal fun boundedLpEngineProblem(): Problem = Problem(
    numBoolVars = 0,
    numIntVars = 3,
    intDomains = Array(3) { IntDomain(0, 1) },
    factors = arrayOf<Factor>(
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
        Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
        Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
    ),
)
