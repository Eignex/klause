package com.eignex.klause.bnb

import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.SolverRequest
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SpatialBnbNodeLpRetryTest {
    private fun squareGraph() = SpatialExpressionGraph(
        columns = listOf(real("x", 1.0, 3.0), real("y", 0.0, 10.0)),
        linearRows = emptyList(),
        ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
        objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
    )

    private fun childNode(
        id: Long,
        parent: BnbNode,
        upper: Boolean,
        bound: BigFraction,
        warmBasis: Any?,
        parentResult: BnbNodeLpResult.Optimal,
    ) = BnbNode(
        id = id,
        parent = parent,
        depth = parent.depth + 1,
        boundChanges = listOf(BnbBoundChange(0, upper = upper, bound)),
        localRows = emptyList(),
        dualBound = parentResult.certifiedBound,
        exactDualBound = null,
        warmBasis = warmBasis,
        branchColumn = 0,
        branchUpper = upper,
        branchFraction = 0.5,
        parentLpObjective = parentResult.objective,
        estimate = parentResult.objective,
    )

    @Test
    fun `live numerical failure retries saved warm basis before cold start`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(
            NumericalSpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, BigFraction.ofLong(2L), rootBasis, rootRes)

            factory.resetCounts()
            factory.armLiveNumericalFailure()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )

            assertFalse(childRes.isFallback)
            assertEquals(1.0, childRes.objective, 1e-5)
            assertTrue(factory.warmSolveCalls > 0)
            assertEquals(0, factory.coldSolveCalls)
        }
    }

    @Test
    fun `persistent numerical failure discards poisoned warm basis for child`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(
            NumericalSpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, BigFraction.ofLong(2L), rootBasis, rootRes)
            val grandChild = childNode(
                2L, child, upper = true, BigFraction.of(3L, 2L), warmBasis = null, rootRes,
            )

            factory.resetCounts()
            factory.armAllNumerical()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )
            assertTrue(childRes.isFallback)
            assertEquals(null, childRes.basis)
            assertTrue(factory.coldSolveCalls > 0)

            factory.resetCounts()
            factory.disarmAllNumerical()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertFalse(grandChildRes.isFallback)
            assertEquals(1.0, grandChildRes.objective, 1e-5)
            assertEquals(0, factory.warmSolveCalls)
            assertTrue(factory.coldSolveCalls > 0)
        }
    }

    @Test
    fun `spurious warm infeasible retries cold float basis and recovers optimum`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(
            NumericalSpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, BigFraction.ofLong(2L), rootBasis, rootRes)

            factory.resetCounts()
            factory.armWarmFailure(LpFloatTermination.INFEASIBLE_CANDIDATE)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )

            assertFalse(childRes.isFallback)
            assertEquals(1.0, childRes.objective, 1e-5)
            assertTrue(factory.liveReuseCalls > 0)
            assertTrue(factory.warmSolveCalls > 0)
            assertTrue(factory.coldSolveCalls > 0)
        }
    }

    @Test
    fun `cold confirmed infeasible prunes after unrefuted warm retry`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(
            NumericalSpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, BigFraction.ofLong(2L), rootBasis, rootRes)

            factory.resetCounts()
            factory.armAll(LpFloatTermination.INFEASIBLE_CANDIDATE)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            assertIs<BnbNodeLpResult.Infeasible>(adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never))
            assertTrue(factory.coldSolveCalls > 0)
        }
    }

    @Test
    fun `unrefuted warm infeasible without retry budget stays open and discards warm basis`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(
            NumericalSpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, BigFraction.ofLong(2L), rootBasis, rootRes)

            factory.resetCounts()
            factory.armWarmFailure(LpFloatTermination.INFEASIBLE_CANDIDATE)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never) { factory.infeasibleRayReads > 0 },
            )
            assertTrue(childRes.isFallback)
            assertEquals(null, childRes.basis)
            assertEquals(0, factory.coldSolveCalls)
        }
    }
}

private class NodeRetryProbeEngineFactory : LpEngineFactory by ProductionLpEngineFactory {
    private var injectLive: LpFloatTermination? = null
    private var injectWarm: LpFloatTermination? = null
    private var injectAll: LpFloatTermination? = null
    var liveReuseCalls: Int = 0
        private set
    var warmSolveCalls: Int = 0
        private set
    var coldSolveCalls: Int = 0
        private set
    var infeasibleRayReads: Int = 0
        private set

    fun resetCounts() {
        liveReuseCalls = 0
        warmSolveCalls = 0
        coldSolveCalls = 0
        infeasibleRayReads = 0
    }

    fun armLiveNumericalFailure() {
        injectLive = LpFloatTermination.NUMERICAL
    }

    fun armWarmFailure(termination: LpFloatTermination) {
        injectLive = termination
        injectWarm = termination
    }

    fun armAllNumerical() = armAll(LpFloatTermination.NUMERICAL)

    fun armAll(termination: LpFloatTermination) {
        injectAll = termination
    }

    fun disarmAllNumerical() = disarmAll()

    fun disarmAll() {
        injectLive = null
        injectWarm = null
        injectAll = null
    }

    override fun newPersistentSolver(request: SolverRequest): PersistentLpSolver {
        val delegate = RevisedSimplex(
            model = request.model,
            cancellation = request.cancellation,
            refactorUpdateLimit = request.refactorUpdateLimit,
            iterationLimit = request.iterationLimit,
            workLimit = request.workLimit,
            trackDegeneracy = request.trackDegeneracy,
            pricing = request.pricing,
            feasibilityTolerance = request.feasibilityTolerance,
        )
        return object : PersistentLpSolver by delegate {
            private var injectedTermination: LpFloatTermination? = null

            override val lastTermination: LpFloatTermination?
                get() = injectedTermination ?: delegate.lastTermination

            override val lastMetrics: LpSolveMetrics
                get() = if (injectedTermination != null) LpSolveMetrics() else delegate.lastMetrics

            override val infeasibleRay: DoubleArray?
                get() {
                    infeasibleRayReads++
                    return if (injectedTermination != null) null else delegate.infeasibleRay
                }

            override fun discardRetainedBasis() {
                injectLive = null
                injectedTermination = null
                delegate.discardRetainedBasis()
            }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                val hadRetained = delegate.hasRetainedFactors
                if (hadRetained) {
                    liveReuseCalls++
                    val term = injectLive ?: injectAll
                    if (term != null) {
                        injectLive = null
                        injectedTermination = term
                        return null
                    }
                } else {
                    coldSolveCalls++
                    val term = injectAll
                    if (term != null) {
                        injectedTermination = term
                        return null
                    }
                }
                injectedTermination = null
                return delegate.resolveBounds(allowance)
            }

            override fun solve(warm: Basis?): FloatLpResult? {
                if (warm != null) warmSolveCalls++ else coldSolveCalls++
                val term = if (warm != null) injectWarm ?: injectAll else injectAll
                if (term != null) {
                    if (warm != null) injectWarm = null
                    injectedTermination = term
                    return null
                }
                injectedTermination = null
                return delegate.solve(warm)
            }
        }
    }
}
