package com.eignex.klause.lp.bounding

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RecordingLpEngineFactory
import com.eignex.klause.lp.engine.TableauCutRequest
import com.eignex.klause.lp.engine.persistentEngineFactory
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.hours
import kotlin.time.TestTimeSource

class LpEngineRootTest {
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
            BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = true,
                probe = false, cuts = false, rootCutHarvest = false), lpConfig = null,
                nodeBudget = NodeBudget(10_000L),
                cancellation = ExecutionControl.until(TestTimeSource().markNow() + 1.hours)).lpParams(),
            sink, LpSolveContext(factory),
            nodeWorkAllowance = { offeredWork }).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            val shared = engine.initializedSearch(cp)
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            offeredWork = 1_000_000L
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            val before = sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes
            shared.push(SearchDecision.IntAtLeast(0, 1L))

            val pruned = engine.pruneNode(cp.session, 16.0, -1, true)

            assertTrue(pruned)
            val after = sink.snapshot().lp.phases["COMPONENT_LIFECYCLE_NODE"]?.outcomes
            assertTrue(checkNotNull(after?.get("SOLVED")) > checkNotNull(before?.get("SOLVED")))
            assertTrue(checkNotNull(after["REUSED"]) > checkNotNull(before["REUSED"]))
            assertNull(engine.rootRoundingWarmStart)
            assertNull(engine.rootPrimalTargets)
            assertNotNull(sink.snapshot().lp.phases["COMPONENT_ADMISSION_NODE"]?.outcomes?.get("ADMITTED"))
        }
    }

    private val startupOpsPerNode = 20_000L
    private val startupOrdinaryCapacity = startupOpsPerNode * LpBoundingTuning.DEFAULT.ladderWarmup

    @Test
    fun `ordinary credit can resume after the retained startup bucket runs out`() {
        withUnfinishedRetainedRoot(1_300_000L) { engine, session, sink, rootCost ->
            assertTrue(rootCost > startupOrdinaryCapacity + startupOpsPerNode)
            val root = sink.snapshot().lp.nodePasses.sum
            assertFalse(engine.pruneNode(session, 1000.0, -1, true))
            val retained = sink.snapshot().lp.nodePasses.sum
            assertTrue(retained > root)
            engine.hasComponentHintIncumbent = { true }
            val rootDebtChecks = ((rootCost - startupOrdinaryCapacity) / startupOpsPerNode + 3).toInt()

            repeat(rootDebtChecks) { engine.pruneNode(session, 1000.0, -1, true) }

            assertEquals(retained, sink.snapshot().lp.nodePasses.sum)
            repeat(320) { engine.pruneNode(session, 1000.0, -1, true) }
            assertTrue(sink.snapshot().lp.nodePasses.sum > retained)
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
        val factory = persistentEngineFactory { request ->
            val delegate = request.production()
            object : PersistentLpSolver by delegate {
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
            val shared = engine.initializedSearch(cp)
            val before = engine.totalSolveWork()
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            val rootCost = engine.totalSolveWork() - before
            assertNotNull(engine.propagator.componentOwnerIdentity)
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
            val shared = engine.initializedSearch(cp)
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            assertNotNull(engine.propagator.componentOwnerIdentity)
            val root = sink.snapshot().lp.nodePasses.sum
            shared.push(SearchDecision.IntAtLeast(0, 1L))

            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))

            assertTrue(sink.snapshot().lp.nodePasses.sum > root)
        }
    }

    @Test
    fun `a completed retained root reopens when its consultation inputs change`() {
        for (acceptedIncumbent in listOf(false, true)) {
            withSettledRetainedRoot { engine, session, sink ->
                val cutoff = if (acceptedIncumbent) 1000.0 else 999.0
                val settled = sink.snapshot().lp.solves.sum
                engine.hasComponentHintIncumbent = { acceptedIncumbent }

                assertFalse(engine.pruneNode(session, cutoff, -1, true))

                assertTrue(sink.snapshot().lp.solves.sum > settled)
            }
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
            val shared = engine.initializedSearch(cp)
            assertFalse(engine.pruneNode(cp.session, 1000.0, -1, true))
            assertNotNull(engine.propagator.componentOwnerIdentity)
            val settled = sink.snapshot().lp.solves.sum
            if (expensive) {
                val rootDebt = engine.totalSolveWork() - startupOrdinaryCapacity
                repeat((rootDebt / startupOpsPerNode + 2).toInt()) { engine.pruneNode(cp.session, 1000.0, -1, true) }
                assertEquals(settled, sink.snapshot().lp.solves.sum)
            }
            exercise(engine, cp.session, sink)
        }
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
            val shared = engine.initializedSearch(cp)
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
            val shared = engine.initializedSearch(cp)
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
    fun `invocation boundaries pause root layout without cancelling its lifetime`() {
        val problem = boundedLpEngineProblem().bake()
        var current: LpEngine? = null
        var sliceStart = Long.MAX_VALUE
        val invocation = ExecutionControl { (current?.totalSolveWork() ?: 0L) > sliceStart }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), cancellation = invocation),
            SolveStatsSink("root-layout-invocation-boundary"),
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
        var rootPolls = 0
        val rootToken = ExecutionControl { rootPolls++ > 0 }
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(3) { 2L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false)), SolveStatsSink("retained-root-preparation"),
            projections = FactorProjectionProviders.Default.prepare(problem)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.initializedSearch(cp)
            val relaxer = assertNotNull(engine.lpRelaxer)
            assertTrue(engine.prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never))

            val root = engine.rootLpRelaxationBound(relaxer, emptyList(), rootToken)
            val node = assertNotNull(engine.nodeRelaxation(relaxer, cp.session))
            val bound = assertNotNull(engine.solveNode(node.model, null, ExecutionControl.Never)?.second).objective

            assertTrue(root.isNaN())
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
            val shared = engine.initializedSearch(cp)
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
            Linear.exact(intArrayOf(Term.ofIntVar(2 * block), Term.ofIntVar(2 * block + 1)),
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
            Linear.exact(intArrayOf(Term.ofIntVar(2 * block), Term.ofIntVar(2 * block + 1)),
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
        LpEngine(problem, LinearObjective(intCoefficients = LongArray(4) { -1L }),
            LpParams(lpPlan = LpPlan(bounding = true, componentOwnership = true,
                probe = false, rootCutHarvest = false), solveBudgetMillis = 30_000L),
            SolveStatsSink("ordinary-root-cuts"), LpSolveContext(factory)).use { engine ->
            val cp = CpSearchComponent(PropagationSession(problem))
            engine.initializedSearch(cp)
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
        }
    }
}
