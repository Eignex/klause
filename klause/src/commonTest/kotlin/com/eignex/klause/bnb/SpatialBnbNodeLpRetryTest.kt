package com.eignex.klause.bnb

import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RevisedSimplex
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

    private fun slackSquareGraph(): SpatialExpressionGraph {
        val slack = BigFraction.ofLong(2L).reciprocal()
        val row = SpatialLinearRow(
            intArrayOf(1),
            doubleArrayOf(1.0),
            lower = Double.NEGATIVE_INFINITY,
            upper = 3.75,
            readsSlack = true,
            exactRowAbsTol = slack,
        )
        return SpatialExpressionGraph(
            columns = listOf(real("x", 1.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = listOf(row),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
    }

    private fun childNode(
        id: Long,
        parent: BnbNode,
        upper: Boolean,
        bound: ExactLpNumber,
        warmBasis: Basis?,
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
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(SpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, ExactLpNumber.of(2L), rootBasis, rootRes)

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
    fun `slack open unwidened infeasible node skips cold retry and reuses live factors on children`() {
        val factory = NodeRetryProbeEngineFactory()
        val checker = accepting { (x, y) ->
            y.takeIf { x in 1.0..3.0 && y <= 3.75 + 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val root = rootNode(id = 0L)
        assertNotNull(
            SpatialBnbAdapter.open(slackSquareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = false, ExactLpNumber.of(2L), rootBasis, rootRes)
            val grandChild = childNode(
                2L, child, upper = true, ExactLpNumber.of(BigFraction.of(5L, 2L)), rootBasis, rootRes,
            )

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )
            assertTrue(childRes.isFallback)
            assertEquals(rootBasis, childRes.basis)
            assertEquals(0, factory.coldSolveCalls)
            assertEquals(0, factory.warmSolveCalls)
            assertTrue(factory.liveReuseCalls > 0)

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertTrue(grandChildRes.isFallback)
            assertEquals(0, factory.coldSolveCalls)
            assertEquals(0, factory.warmSolveCalls)
            assertTrue(factory.liveReuseCalls > 0)
        }
    }

    @Test
    fun `sustained unwidened infeasible streak escalates to cold retry and drops basis`() {
        val factory = NodeRetryProbeEngineFactory()
        val checker = accepting { (x, y) ->
            y.takeIf { x in 1.0..3.0 && y <= 3.75 + 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 0.5,
            tuning = BnbTuning.DEFAULT.copy(nodeLpUnwidenedInfeasibleStreakLimit = 1),
        )
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val root = rootNode(id = 0L)
        assertNotNull(
            SpatialBnbAdapter.open(slackSquareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = false, ExactLpNumber.of(2L), rootBasis, rootRes)
            val grandChild = childNode(
                2L, child, upper = true, ExactLpNumber.of(BigFraction.of(5L, 2L)), rootBasis, rootRes,
            )

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )
            assertTrue(childRes.isFallback)
            assertEquals(rootBasis, childRes.basis)
            assertEquals(0, factory.coldSolveCalls)

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertTrue(grandChildRes.isFallback)
            assertEquals(null, grandChildRes.basis)
            assertTrue(factory.coldSolveCalls > 0)
            assertEquals(0, factory.warmSolveCalls)
        }
    }

    @Test
    fun `spurious unrefuted infeasible cold retry discards live basis and warm basis for child`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(SpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, ExactLpNumber.of(2L), rootBasis, rootRes)
            val grandChild = childNode(
                2L, child, upper = true, ExactLpNumber.of(BigFraction.of(3L, 2L)), warmBasis = null, rootRes,
            )

            factory.resetCounts()
            factory.armAllUnrefutedInfeasible()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )
            assertTrue(childRes.isFallback)
            assertEquals(null, childRes.basis)
            assertTrue(factory.coldSolveCalls > 0)

            factory.resetCounts()
            factory.disarmAllUnrefutedInfeasible()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertFalse(grandChildRes.isFallback)
            assertEquals(1.0, grandChildRes.objective, 1e-5)
            assertEquals(0, factory.liveReuseCalls)
            assertTrue(factory.coldSolveCalls > 0)
        }
    }

    @Test
    fun `post escalation unwidened infeasible plunge reuses fresh cold live factors`() {
        val factory = NodeRetryProbeEngineFactory()
        val checker = accepting { (x, y) ->
            y.takeIf { x in 1.0..3.0 && y <= 3.75 + 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 0.5,
            tuning = BnbTuning.DEFAULT.copy(nodeLpUnwidenedInfeasibleStreakLimit = 1),
        )
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val root = rootNode(id = 0L)
        assertNotNull(
            SpatialBnbAdapter.open(slackSquareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = false, ExactLpNumber.of(2L), rootBasis, rootRes)
            val grandChild = childNode(
                2L, child, upper = true, ExactLpNumber.of(BigFraction.of(5L, 2L)), rootBasis, rootRes,
            )
            val greatGrandChild = childNode(
                3L, grandChild, upper = true, ExactLpNumber.of(BigFraction.of(9L, 4L)), warmBasis = null, rootRes,
            )

            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertTrue(grandChildRes.isFallback)
            assertEquals(null, grandChildRes.basis)

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(greatGrandChild, ExecutionControl.Never))
            val greatRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(greatGrandChild, grandChildRes.basis, ExecutionControl.Never),
            )
            assertTrue(greatRes.isFallback)
            assertTrue(factory.liveReuseCalls > 0)
            assertEquals(0, factory.coldSolveCalls)
            assertEquals(0, factory.warmSolveCalls)
        }
    }

    @Test
    fun `non shallow backtrack resets unwidened infeasible streak`() {
        val factory = NodeRetryProbeEngineFactory()
        val checker = accepting { (x, y) ->
            y.takeIf { x in 1.0..3.0 && y <= 3.75 + 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 0.5,
            tuning = BnbTuning.DEFAULT.copy(
                nodeLpLiveReuseMaxPopDepth = 0,
                nodeLpUnwidenedInfeasibleStreakLimit = 1,
            ),
        )
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val root = rootNode(id = 0L)
        assertNotNull(
            SpatialBnbAdapter.open(slackSquareGraph(), config, checker, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val left = childNode(1L, root, upper = false, ExactLpNumber.of(2L), rootBasis, rootRes)
            val right = childNode(
                2L, root, upper = false, ExactLpNumber.of(BigFraction.of(201L, 100L)), rootBasis, rootRes,
            )

            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(left, ExecutionControl.Never))
            assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(left, left.warmBasis, ExecutionControl.Never))

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(right, ExecutionControl.Never))
            val rightRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(right, right.warmBasis, ExecutionControl.Never),
            )
            assertTrue(rightRes.isFallback)
            assertEquals(rootBasis, rightRes.basis)
            assertTrue(factory.warmSolveCalls > 0)
            assertEquals(0, factory.coldSolveCalls)
        }
    }

    @Test
    fun `persistent numerical failure discards poisoned warm basis for child`() {
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(SpatialBnbAdapter.open(squareGraph(), config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = childNode(1L, root, upper = true, ExactLpNumber.of(2L), rootBasis, rootRes)
            val grandChild = childNode(
                2L, child, upper = true, ExactLpNumber.of(BigFraction.of(3L, 2L)), warmBasis = null, rootRes,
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
}

private class NodeRetryProbeEngineFactory : LpEngineFactory by ProductionLpEngineFactory {
    private var injectLiveNumerical = false
    private var injectAllNumerical = false
    private var injectAllUnrefutedInfeasible = false
    var liveReuseCalls: Int = 0
        private set
    var warmSolveCalls: Int = 0
        private set
    var coldSolveCalls: Int = 0
        private set

    fun resetCounts() {
        liveReuseCalls = 0
        warmSolveCalls = 0
        coldSolveCalls = 0
    }

    fun armLiveNumericalFailure() {
        injectLiveNumerical = true
    }

    fun armAllNumerical() {
        injectAllNumerical = true
    }

    fun disarmAllNumerical() {
        injectAllNumerical = false
    }

    fun armAllUnrefutedInfeasible() {
        injectAllUnrefutedInfeasible = true
    }

    fun disarmAllUnrefutedInfeasible() {
        injectAllUnrefutedInfeasible = false
    }

    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver {
        val delegate = RevisedSimplex(
            model = model,
            cancellation = cancellation,
            refactorUpdateLimit = refactorUpdateLimit,
            iterationLimit = iterationLimit,
            workLimit = workLimit,
            trackDegeneracy = trackDegeneracy,
            pricing = pricing,
            feasibilityTolerance = feasibilityTolerance,
        )
        return object : PersistentLpSolver by delegate {
            private var rowCount = model.m
            private var injectedTermination: LpFloatTermination? = null

            override val lastTermination: LpFloatTermination?
                get() = injectedTermination ?: delegate.lastTermination

            override val infeasibleRay: DoubleArray?
                get() = if (injectedTermination == LpFloatTermination.INFEASIBLE_CANDIDATE) {
                    DoubleArray(rowCount)
                } else {
                    delegate.infeasibleRay
                }

            override fun adopt(state: LpExactState, token: ExecutionControl): Boolean {
                rowCount = state.model.m
                return delegate.adopt(state, token)
            }

            override fun discardRetainedBasis() {
                injectLiveNumerical = false
                injectedTermination = null
                delegate.discardRetainedBasis()
            }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                val hadRetained = delegate.hasRetainedFactors
                if (hadRetained) {
                    liveReuseCalls++
                    if (injectLiveNumerical || injectAllNumerical) {
                        injectLiveNumerical = false
                        injectedTermination = LpFloatTermination.NUMERICAL
                        return null
                    }
                    if (injectAllUnrefutedInfeasible) {
                        injectedTermination = LpFloatTermination.INFEASIBLE_CANDIDATE
                        return null
                    }
                } else {
                    coldSolveCalls++
                    if (injectAllNumerical) {
                        injectedTermination = LpFloatTermination.NUMERICAL
                        return null
                    }
                    if (injectAllUnrefutedInfeasible) {
                        injectedTermination = LpFloatTermination.INFEASIBLE_CANDIDATE
                        return null
                    }
                }
                injectedTermination = null
                return delegate.resolveBounds(allowance)
            }

            override fun solve(warm: Basis?): FloatLpResult? {
                if (warm != null) warmSolveCalls++ else coldSolveCalls++
                if (injectAllNumerical) {
                    injectedTermination = LpFloatTermination.NUMERICAL
                    return null
                }
                if (injectAllUnrefutedInfeasible) {
                    injectedTermination = LpFloatTermination.INFEASIBLE_CANDIDATE
                    return null
                }
                injectedTermination = null
                return delegate.solve(warm)
            }
        }
    }
}
