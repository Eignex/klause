package com.eignex.klause.bnb

import com.eignex.klause.lp.bnb.lpWarmBasis
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BnbEngineBranchingTest {
    @Test
    fun `pseudocost store retains history past 128 visits and falls back to global average`() {
        val store = PseudocostStore(reliabilityThreshold = 4)
        assertEquals(DEFAULT_PSEUDOCOST, store.globalAvgDown())
        assertEquals(DEFAULT_PSEUDOCOST, store.globalAvgUp())

        repeat(200) {
            store.observe(column = 0, upper = true, deltaObjective = 2.0, fraction = 0.5)
            store.observe(column = 0, upper = false, deltaObjective = 4.0, fraction = 0.5)
        }
        assertTrue(store.isReliable(0))
        assertEquals(200, store.downObservations(0))
        assertEquals(200, store.upObservations(0))
        assertEquals(4.0, store.pseudocostDown(0), 1e-9)
        assertEquals(8.0, store.pseudocostUp(0), 1e-9)

        // Unseen column falls back to global average (4.0 down, 8.0 up), not declaration order.
        assertFalse(store.hasHistory(5))
        assertEquals(4.0, store.pseudocostDown(5), 1e-9)
        assertEquals(8.0, store.pseudocostUp(5), 1e-9)
    }

    @Test
    fun `reliability brancher prefers history candidate over fallback when probe budget is exhausted`() {
        val store = PseudocostStore(reliabilityThreshold = 8)
        // Column 0 has positive observed gains below global average (pulled up by column 2).
        store.observe(column = 0, upper = true, deltaObjective = 2.5, fraction = 0.5)
        store.observe(column = 0, upper = false, deltaObjective = 2.5, fraction = 0.5)
        store.observe(column = 2, upper = true, deltaObjective = 25.0, fraction = 0.5)
        store.observe(column = 2, upper = false, deltaObjective = 25.0, fraction = 0.5)

        val adapter = object : IntegerNodeAdapter(numColumns = 3, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = error("unused")
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = error("unused")
            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
            override fun probeColumn(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                column: Int,
                floorValue: Long,
                iterationLimit: Int,
                stop: ExecutionControl,
            ): BnbProbeResult = error("must not probe once budget is exhausted")
        }
        val config = BnbConfig(reliabilityThreshold = 8, initialProbeIterations = 100L, probeIterationRatio = 0.0)
            .withLpTolerances()
        val stats = BnbStats().apply { probeLpIterations = 100L }
        val brancher = ReliabilityBrancher(store, config)
        val split = assertIs<BranchSelection.Split>(
            brancher.select(
                rootNode(bound = 0.0),
                BnbLpPoint(adapter, relaxationOptimum(0.0, doubleArrayOf(0.5, 0.5, 0.0))),
                adapter,
                stats,
                ExecutionControl.Never,
            ),
        )
        assertEquals(0, split.column)
        assertEquals(BnbBranchSource.PSEUDOCOST, split.source)
    }

    @Test
    fun `reliability brancher does not overwrite reliable candidate ranked below an unobserved candidate`() {
        val store = PseudocostStore(reliabilityThreshold = 2)
        // Column 0 is reliable with strong gain; column 2 inflates global average so unseen column 1 sorts first.
        repeat(2) {
            store.observe(column = 0, upper = true, deltaObjective = 10.0, fraction = 0.5)
            store.observe(column = 0, upper = false, deltaObjective = 10.0, fraction = 0.5)
            store.observe(column = 2, upper = true, deltaObjective = 50.0, fraction = 0.5)
            store.observe(column = 2, upper = false, deltaObjective = 50.0, fraction = 0.5)
        }
        val adapter = object : IntegerNodeAdapter(numColumns = 3, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = error("unused")
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = error("unused")
            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
            override fun probeColumn(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                column: Int,
                floorValue: Long,
                iterationLimit: Int,
                stop: ExecutionControl,
            ): BnbProbeResult = BnbProbeResult(
                down = BnbProbeSide(objective = result.objective + 1e-9, infeasible = false, iterations = 2),
                up = BnbProbeSide(objective = result.objective + 1e-9, infeasible = false, iterations = 2),
            )
        }
        val brancher = ReliabilityBrancher(store, BnbConfig(reliabilityThreshold = 2).withLpTolerances())
        val split = assertIs<BranchSelection.Split>(
            brancher.select(
                rootNode(bound = 0.0),
                BnbLpPoint(adapter, relaxationOptimum(0.0, doubleArrayOf(0.4, 0.5, 0.0))),
                adapter,
                BnbStats(),
                ExecutionControl.Never,
            ),
        )
        assertEquals(0, split.column)
        assertEquals(BnbBranchSource.PSEUDOCOST, split.source)
    }

    @Test
    fun `reliability brancher keeps partially observed candidate as pseudocost once budget tightens`() {
        val store = PseudocostStore(reliabilityThreshold = 8)
        repeat(4) {
            store.observe(column = 0, upper = true, deltaObjective = 5.0, fraction = 0.5)
            store.observe(column = 0, upper = false, deltaObjective = 5.0, fraction = 0.5)
        }
        val adapter = object : IntegerNodeAdapter(numColumns = 2, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = error("unused")
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = error("unused")
            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
            override fun probeColumn(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                column: Int,
                floorValue: Long,
                iterationLimit: Int,
                stop: ExecutionControl,
            ): BnbProbeResult = BnbProbeResult(
                down = BnbProbeSide(objective = result.objective + 1.0, infeasible = false, iterations = 4),
                up = BnbProbeSide(objective = result.objective + 1.0, infeasible = false, iterations = 4),
            )
        }
        val config = BnbConfig(
            reliabilityThreshold = 8,
            initialProbeIterations = 1000L,
            probeIterationRatio = 0.0,
            maxProbeIterationsPerSide = 100,
        )
        // With 40% probe budget remaining, 4 observations per side already qualifies as reliable.
        val stats = BnbStats().apply {
            nonRootLpSolves = 10L
            nonRootLpIterations = 120L
            probeLpIterations = 600L
        }
        val split = assertIs<BranchSelection.Split>(
            ReliabilityBrancher(store, config).select(
                rootNode(bound = 0.0),
                BnbLpPoint(adapter, relaxationOptimum(0.0, doubleArrayOf(0.5, 0.5))),
                adapter,
                stats,
                ExecutionControl.Never,
            ),
        )
        assertEquals(0, split.column)
        assertEquals(BnbBranchSource.PSEUDOCOST, split.source)
    }

    @Test
    fun `reliability brancher falls back to unseen candidate when all known candidates have zero gain`() {
        val store = PseudocostStore(reliabilityThreshold = 8)
        store.observe(column = 0, upper = true, deltaObjective = 0.0, fraction = 0.5)
        store.observe(column = 0, upper = false, deltaObjective = 0.0, fraction = 0.5)
        store.observe(column = 2, upper = true, deltaObjective = 10.0, fraction = 0.5)
        store.observe(column = 2, upper = false, deltaObjective = 10.0, fraction = 0.5)
        val adapter = object : IntegerNodeAdapter(numColumns = 3, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = error("unused")
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = error("unused")
            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
        }
        val config = BnbConfig(initialProbeIterations = 10L, probeIterationRatio = 0.0).withLpTolerances()
        val stats = BnbStats().apply { probeLpIterations = 10L }
        val split = assertIs<BranchSelection.Split>(
            ReliabilityBrancher(store, config).select(
                rootNode(bound = 0.0),
                BnbLpPoint(adapter, relaxationOptimum(0.0, doubleArrayOf(0.5, 0.5, 0.0))),
                adapter,
                stats,
                ExecutionControl.Never,
            ),
        )
        assertEquals(1, split.column)
        assertEquals(BnbBranchSource.FALLBACK, split.source)
    }

    @Test
    fun `driver solves accurately after pivot capped strong branching probes and matching warm starts`() {
        val model = binaryKnapsackModel()
        numericalDriver(model).use { driver ->
            val root = rootNode()
            assertEquals(true, driver.syncTo(root))
            val (_, rootOpt) = driver.solveCurrentFloat(root, null, ExecutionControl.Never)
            val optimalRoot = requireNotNull(rootOpt)
            assertEquals(-22.0 / 3.0, optimalRoot.objective, 1e-6)

            // A 1-pivot probe leaves the driver able to resume accurately with the retained basis.
            val probe = requireNotNull(
                driver.probeColumnFloat(
                    column = 0,
                    floorValue = 0L,
                    parentBasis = optimalRoot.basis,
                    iterationLimit = 1,
                    stop = ExecutionControl.Never,
                ),
            )
            assertTrue(probe.down.infeasible || probe.down.objective != null)
            assertTrue(probe.up.infeasible || probe.up.objective != null)

            val (_, resumed) = requireNotNull(
                driver.solver.solveFloat(warm = optimalRoot.basis, token = ExecutionControl.Never),
            )
            val resumedOpt = requireNotNull(resumed)
            assertTrue(resumedOpt.optimal)
            assertEquals(-22.0 / 3.0, resumedOpt.objective, 1e-6)

            val child = BnbNode(
                id = 2L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = false, 1L)),
                localRows = emptyList(),
                dualBound = optimalRoot.objective,
                exactDualBound = null,
                warmBasis = optimalRoot.basis,
                branchColumn = 0,
                branchUpper = false,
                branchFraction = 1.0 / 3.0,
                parentLpObjective = optimalRoot.objective,
                estimate = optimalRoot.objective,
            )
            assertEquals(true, driver.syncTo(child))
            val (_, childOpt) = driver.solveCurrentFloat(child, child.lpWarmBasis, ExecutionControl.Never)
            assertEquals(-7.0, requireNotNull(childOpt).objective, 1e-6)
        }
    }

    @Test
    fun `reliability brancher scales probe budget from non root iterations rather than root lp iterations`() {
        val store = PseudocostStore(reliabilityThreshold = 4)
        var probeCalls = 0
        val adapter = object : IntegerNodeAdapter(numColumns = 2, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = error("unused")
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = error("unused")
            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
            override fun probeColumn(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                column: Int,
                floorValue: Long,
                iterationLimit: Int,
                stop: ExecutionControl,
            ): BnbProbeResult {
                probeCalls++
                return BnbProbeResult(
                    down = BnbProbeSide(objective = result.objective + 1.0, infeasible = false, iterations = 10),
                    up = BnbProbeSide(objective = result.objective + 1.0, infeasible = false, iterations = 10),
                )
            }
        }
        val config = BnbConfig(initialProbeIterations = 100L, probeIterationRatio = 0.5)
        // Root LP alone had 10,000 iterations while non-root iterations are 0; initial budget (100) is spent.
        val stats = BnbStats().apply {
            totalLpIterations = 10_000L
            nonRootLpIterations = 0L
            probeLpIterations = 100L
        }
        val split = assertIs<BranchSelection.Split>(
            ReliabilityBrancher(store, config).select(
                rootNode(bound = 0.0),
                BnbLpPoint(adapter, relaxationOptimum(0.0, doubleArrayOf(0.5, 0.5))),
                adapter,
                stats,
                ExecutionControl.Never,
            ),
        )
        assertEquals(0, probeCalls)
        assertEquals(BnbBranchSource.FALLBACK, split.source)
    }
}
