package com.eignex.klause.bnb

import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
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
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.BasisUpdate
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SpatialBnbNodeLpTest {
    private fun slackRow(
        column: Int,
        slack: BigFraction,
        lower: Double = Double.NEGATIVE_INFINITY,
        upper: Double = Double.POSITIVE_INFINITY,
    ) = SpatialLinearRow(
        intArrayOf(column), doubleArrayOf(1.0), lower = lower, upper = upper, readsSlack = true, exactRowAbsTol = slack,
    )

    private fun assertOneTangentRound(
        graph: SpatialExpressionGraph,
        checker: SpatialWitnessChecker,
        relaxed: BnbNodeLpResult.Optimal,
    ) {
        val root = rootNode(id = 0L)

        var singleRoundPolls = 0
        val singleRound = SpatialBnbConfig(numericalMode = true, maxTangentRoundsPerNode = 1)
        openAdapter(graph, singleRound, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val counting = ExecutionControl {
                singleRoundPolls++
                false
            }
            val refined = assertIs<BnbNodeLpResult.Optimal>(adapter.separateNodeCuts(root, relaxed, counting))
            val outcome = adapter.checkPrimalPoint(root, refined, counting)
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
        }

        var polls = 0
        val threeRounds = SpatialBnbConfig(numericalMode = true, maxTangentRoundsPerNode = 3)
        openAdapter(graph, threeRounds, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val limited = ExecutionControl { ++polls > singleRoundPolls }
            val refined = assertIs<BnbNodeLpResult.Optimal>(adapter.separateNodeCuts(root, relaxed, limited))
            val outcome = adapter.checkPrimalPoint(root, refined, limited)
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
        }
    }

    @Test
    fun `spatial bnb proves dual bound on unwidened source rows`() {
        // Minimize y subject to x in [2, 3], y = x^2, y >= 5 with row slack 0.5 -> source optimum is 5, not 4.5.
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 2.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = listOf(slackRow(column = 1, slack, lower = 5.0)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val checker = accepting { (x, y) ->
            y.takeIf { x in 2.0..3.0 && y >= 5.0 - 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5)
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
            assertTrue(opt.dualBound >= 5.0 - 1e-6, "Expected source-row dual bound >= 5.0, got ${opt.dualBound}")
            assertEquals(5.0, opt.objective, 1e-5)
        }
    }

    @Test
    fun `spatial bnb keeps slack feasible node when unwidened lp is infeasible`() {
        // Minimize y subject to x in [2, 3], y = x^2, y <= 3.75 with row slack 0.5 -> feasible at x = 2, y = 4.
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 2.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = listOf(slackRow(column = 1, slack, upper = 3.75)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val checker = accepting { (x, y) ->
            y.takeIf { x in 2.0..3.0 && y <= 3.75 + 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5, satisfactionOnly = true)
        openAdapter(graph, config, checker).use {
            assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
        }
    }

    @Test
    fun `spatial bnb preserves guarded local row slack through row stamping`() {
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("a", BnbColumnKind.BOOLEAN, 0.0, 1.0),
                real("x", 2.0, 3.0),
                real("y", 0.0, 10.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(1), 2)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
            guardedRows = listOf(
                SpatialGuardedRow(
                    activatorColumn = 0,
                    activeWhenTrue = true,
                    row = slackRow(column = 2, slack, upper = 3.75),
                ),
                SpatialGuardedRow(
                    activatorColumn = 0,
                    activeWhenTrue = false,
                    row = slackRow(column = 2, slack, upper = 2.0),
                ),
            ),
        )
        val checker = accepting { (a, x, y) ->
            val okGuard = (a < 0.5 && y <= 2.5) || (a >= 0.5 && y <= 4.25)
            y.takeIf { x in 2.0..3.0 && okGuard && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5, satisfactionOnly = true)
        openAdapter(graph, config, checker).use {
            assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
        }
    }

    @Test
    fun `checkPrimalPoint stops tangent rounds on non-optimal refinement`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 2.0), real("y", 0.0, 4.0), real("z", Double.NEGATIVE_INFINITY, 0.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val checker = accepting(exact = false) { pt -> pt[2].takeIf { abs(pt[1] - pt[0] * pt[0]) <= 1e-6 } }
        val violated = relaxationOptimum(objective = 0.0, primal = doubleArrayOf(1.0, 0.0, 0.0))

        assertOneTangentRound(graph, checker, violated)
    }

    @Test
    fun `numerical spatial node lp should yield on per-query restart allowance instead of spinning`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 4.0), real("y", 0.0, 16.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 2.0, upper = 20.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning.DEFAULT.copy(
                spatialNodeLpMaxRestarts = 2,
                spatialNodeLpPivotFactor = 2,
                spatialNodeLpPivotBase = 10,
            ),
        )
        val context = LpSolveContext.finite(
            true,
            simplexToleranceFor(config.feasibilityTolerance),
            tuning = config.lpEngineTuning,
        ).copy(engineFactory = SingularRestartEngineFactory())
        var polls = 0
        val stop = ExecutionControl { ++polls > 1_000 }
        val root = rootNode(id = 0L)

        requireNotNull(SpatialBnbAdapter.open(graph, config, rejecting, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, stop))
            val result = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, stop))

            assertTrue(result.isFallback)
            assertFalse(stop())
        }

        val unboundedConfig = config.copy(
            tuning = config.tuning.copy(
                spatialNodeLpMaxRestarts = 0,
                spatialNodeLpPivotFactor = 0,
                spatialNodeLpPivotBase = 0,
            ),
        )
        var unboundedPolls = 0
        val unboundedStop = ExecutionControl { ++unboundedPolls > 1_000 }
        requireNotNull(
            SpatialBnbAdapter.open(graph, unboundedConfig, rejecting, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, unboundedStop))
            assertIs<BnbNodeLpResult.Indeterminate>(adapter.solveNodeLp(root, null, unboundedStop))
            assertTrue(unboundedStop())
        }
    }

    @Test
    fun `unsplittable numerical leaf should finish a yielded node lp under the containing solve budget`() {
        // Pairwise bounds sum to 2(x + y + z) <= 3, contradicting x + y + z >= 2, while FBBT over [0, 1]^3
        // cannot tighten any bound and proving infeasibility takes more than one simplex pivot.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 1.0), real("y", 0.0, 1.0), real("z", 0.0, 1.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 1.0),
                SpatialLinearRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 1.0),
                SpatialLinearRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 1.0),
                SpatialLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), lower = 2.0, upper = 3.0),
            ),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning.DEFAULT.copy(
                spatialNodeLpPivotFactor = 0,
                spatialNodeLpPivotBase = 1,
                spatialNodeLpMaxRestarts = 0,
            ),
        )
        val root = rootNode(id = 0L)

        openAdapter(graph, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val initial = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            assertTrue(initial.isFallback)

            assertEquals(BnbIncumbentCheck.Infeasible, adapter.checkPrimalPoint(root, initial, ExecutionControl.Never))
        }
    }

    @Test
    fun `unsplittable numerical leaf should preserve unbounded confirmation from escalated node lp`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", 0.0, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
            ),
            linearRows = listOf(
                SpatialLinearRow(
                    intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), lower = 8.0, upper = Double.POSITIVE_INFINITY,
                ),
                SpatialLinearRow(
                    intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), lower = 7.0, upper = Double.POSITIVE_INFINITY,
                ),
            ),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(-1.0, -1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            optimalityTolerance = OptimalityTolerance(SemanticRational.fromDouble(1e-4)),
            tuning = BnbTuning.DEFAULT.copy(
                spatialNodeLpPivotFactor = 0,
                spatialNodeLpPivotBase = 1,
                spatialNodeLpMaxRestarts = 0,
            ),
        )
        val rayConfirmed = "unbounded-ray"

        requireNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = rejecting,
                checkUnboundedRay = { _, dir, _ -> if (dir.any { it > 0.0 }) rayConfirmed else null },
            ),
        ).use { adapter ->
            val terminal = BnbEngine(adapter, tightPruning).run(ExecutionControl.Never)
            val unbounded = assertIs<BnbTerminal.Unbounded>(terminal)
            assertEquals(rayConfirmed, unbounded.witness)
        }
    }

    @Test
    fun `float OBBT compensates for row tolerance slack on open columns`() {
        // 10*x - 10*z >= 0 and 10*x + 10*z >= 0 (each with rowAbsTol = 1.0) leave FBBT open on x and z,
        // while LP OBBT gives unrelaxed x >= 0 with duals 0.05 each and slack penalty 0.1 -> x >= -0.1.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
                real("z", Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
            ),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(0, 2),
                    coefficients = doubleArrayOf(10.0, -10.0),
                    lower = 0.0,
                    upper = Double.POSITIVE_INFINITY,
                    readsSlack = true,
                    exactRowAbsTol = BigFraction.ONE,
                ),
                SpatialLinearRow(
                    columns = intArrayOf(0, 2),
                    coefficients = doubleArrayOf(10.0, 10.0),
                    lower = 0.0,
                    upper = Double.POSITIVE_INFINITY,
                    readsSlack = true,
                    exactRowAbsTol = BigFraction.ONE,
                ),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0, 0.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        openAdapter(graph, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val branch = adapter.onUnboundedRelaxation(
                root,
                BnbNodeLpResult.Unbounded(doubleArrayOf(0.0, 0.0, 0.0), doubleArrayOf(0.0, -1.0, 0.0)),
                ExecutionControl.Never,
            )
            val tightened = assertIs<BnbBranch>(branch)
            val lowerChange = tightened.children.single().boundChanges.first { it.column == 0 && !it.upper }
            assertTrue(
                lowerChange.bound.approximation <= -0.1,
                "OBBT tightened x lower bound to ${lowerChange.bound.approximation}, cutting off -0.1",
            )
        }
    }

    @Test
    fun `infeasible OBBT on huge lower bound produces contradictory child`() {
        val huge = 1e16
        // Pairwise rows 2*(w1+w2+w3) <= 3 contradict w1+w2+w3 >= 2; FBBT cannot refute [0, 1]^3 so OBBT proves it.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", huge, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
                real("w1", 0.0, 1.0),
                real("w2", 0.0, 1.0),
                real("w3", 0.0, 1.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), upper = 1.0),
                SpatialLinearRow(intArrayOf(2, 4), doubleArrayOf(1.0, 1.0), upper = 1.0),
                SpatialLinearRow(intArrayOf(3, 4), doubleArrayOf(1.0, 1.0), upper = 1.0),
                SpatialLinearRow(intArrayOf(2, 3, 4), doubleArrayOf(1.0, 1.0, 1.0), lower = 2.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0, 0.0, 0.0, 0.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        openAdapter(graph, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val branch = adapter.onUnboundedRelaxation(
                root,
                BnbNodeLpResult.Unbounded(
                    doubleArrayOf(huge, 0.0, 0.5, 0.5, 0.5),
                    doubleArrayOf(0.0, -1.0, 0.0, 0.0, 0.0),
                ),
                ExecutionControl.Never,
            )
            val spec = requireNotNull(branch).children.single()
            val child = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = spec.boundChanges, localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = 0, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Infeasible>(adapter.syncToNode(child, ExecutionControl.Never))
        }
    }

    @Test
    fun `unrefuted infeasible warm start retries cold and recovers optimal node lp`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 1.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        val child = BnbNode(
            id = 1L, parent = root, depth = 1,
            boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(2L))),
            localRows = emptyList(),
            dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
            branchColumn = 0, branchUpper = true, branchFraction = 0.5,
            parentLpObjective = 1.0, estimate = 1.0,
        )
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        assertNotNull(SpatialBnbAdapter.open(graph, config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            assertFalse(rootRes.isFallback)

            factory.armLiveUnrefutedInfeasible()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(child, null, ExecutionControl.Never))

            assertFalse(childRes.isFallback)
            assertEquals(1.0, childRes.objective, 1e-5)
        }
    }

    @Test
    fun `live numerical failure retries saved warm basis before cold start`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 1.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        assertNotNull(SpatialBnbAdapter.open(graph, config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(2L))),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = rootBasis,
                branchColumn = 0, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = 1.0, estimate = 1.0,
            )

            factory.resetCounts()
            factory.armLiveNumericalFailure()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )

            assertFalse(childRes.isFallback)
            assertEquals(1.0, childRes.objective, 1e-5)
            assertEquals(1, factory.warmSolveCalls)
            assertEquals(0, factory.coldSolveCalls)
        }
    }

    @Test
    fun `slack open unwidened infeasible node skips cold retry and reuses live factors on children`() {
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 1.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = listOf(slackRow(column = 1, slack, upper = 3.75)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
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
        assertNotNull(SpatialBnbAdapter.open(graph, config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = false, ExactLpNumber.of(2L))),
                localRows = emptyList(),
                dualBound = rootRes.certifiedBound, exactDualBound = null, warmBasis = rootBasis,
                branchColumn = 0, branchUpper = false, branchFraction = 0.5,
                parentLpObjective = rootRes.objective, estimate = rootRes.objective,
            )
            val grandChild = BnbNode(
                id = 2L, parent = child, depth = 2,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = true, ExactLpNumber.of(BigFraction.of(5L, 2L))),
                ),
                localRows = emptyList(),
                dualBound = rootRes.certifiedBound, exactDualBound = null, warmBasis = rootBasis,
                branchColumn = 0, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = rootRes.objective, estimate = rootRes.objective,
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
            assertEquals(1, factory.liveReuseCalls)

            factory.resetCounts()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertTrue(grandChildRes.isFallback)
            assertEquals(0, factory.coldSolveCalls)
            assertEquals(0, factory.warmSolveCalls)
            assertEquals(1, factory.liveReuseCalls)
        }
    }

    @Test
    fun `spurious unrefuted infeasible cold retry discards live basis and warm basis for child`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 1.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val factory = NodeRetryProbeEngineFactory()
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val context = LpSolveContext.Production.copy(
            engineFactory = factory,
            numericalDeductions = true,
            feasibilityTolerance = simplexToleranceFor(config.feasibilityTolerance),
        )
        val checker = accepting { (x, y) -> y.takeIf { x in 1.0..3.0 && abs(y - x * x) <= 1e-6 } }
        val root = rootNode(id = 0L)
        assertNotNull(SpatialBnbAdapter.open(graph, config, checker, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val rootRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            val rootBasis = assertNotNull(rootRes.basis)
            val child = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(2L))),
                localRows = emptyList(),
                dualBound = rootRes.certifiedBound, exactDualBound = null, warmBasis = rootBasis,
                branchColumn = 0, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = rootRes.objective, estimate = rootRes.objective,
            )
            val grandChild = BnbNode(
                id = 2L, parent = child, depth = 2,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = true, ExactLpNumber.of(BigFraction.of(3L, 2L))),
                ),
                localRows = emptyList(),
                dualBound = rootRes.certifiedBound, exactDualBound = null, warmBasis = null,
                branchColumn = 0, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = rootRes.objective, estimate = rootRes.objective,
            )

            factory.resetCounts()
            factory.armAllUnrefutedInfeasible()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            val childRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(child, child.warmBasis, ExecutionControl.Never),
            )
            assertTrue(childRes.isFallback)
            assertEquals(null, childRes.basis)
            assertEquals(1, factory.coldSolveCalls)

            factory.resetCounts()
            factory.disarmAllUnrefutedInfeasible()
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(grandChild, ExecutionControl.Never))
            val grandChildRes = assertIs<BnbNodeLpResult.Optimal>(
                adapter.solveNodeLp(grandChild, childRes.basis, ExecutionControl.Never),
            )
            assertFalse(grandChildRes.isFallback)
            assertEquals(1.0, grandChildRes.objective, 1e-5)
            assertEquals(0, factory.liveReuseCalls)
            assertEquals(1, factory.coldSolveCalls)
        }
    }
}

private class NodeRetryProbeEngineFactory : LpEngineFactory by ProductionLpEngineFactory {
    private var injectLiveNumerical = false
    private var injectLiveUnrefutedInfeasible = false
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

    fun armLiveUnrefutedInfeasible() {
        injectLiveUnrefutedInfeasible = true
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
                injectLiveUnrefutedInfeasible = false
                injectedTermination = null
                delegate.discardRetainedBasis()
            }

            override fun resolveBounds(allowance: LpFloatAllowance?): FloatLpResult? {
                val hadRetained = delegate.hasRetainedFactors
                if (hadRetained) {
                    liveReuseCalls++
                    if (injectLiveNumerical) {
                        injectLiveNumerical = false
                        injectedTermination = LpFloatTermination.NUMERICAL
                        return null
                    }
                    if (injectLiveUnrefutedInfeasible || injectAllUnrefutedInfeasible) {
                        injectLiveUnrefutedInfeasible = false
                        injectedTermination = LpFloatTermination.INFEASIBLE_CANDIDATE
                        return null
                    }
                } else {
                    coldSolveCalls++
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

private class SingularRestartEngineFactory : LpEngineFactory by ProductionLpEngineFactory {
    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver = RevisedSimplex(
        model = model,
        cancellation = cancellation,
        refactorUpdateLimit = refactorUpdateLimit,
        iterationLimit = iterationLimit,
        workLimit = workLimit,
        trackDegeneracy = trackDegeneracy,
        pricing = pricing,
        feasibilityTolerance = feasibilityTolerance,
        basisSolverFactory = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun update(
                    pivotRow: Int,
                    entering: Int,
                    spike: IndexedVector,
                    pivotEta: IndexedVector?,
                ): BasisUpdate = BasisUpdate.SINGULAR

                override fun refactorize(basicIndex: IntArray): Boolean =
                    if (basicIndex.any { it < model.n }) false else delegate.refactorize(basicIndex)

                override fun refactorizeRepairing(
                    basicIndex: IntArray,
                    control: BasisRepairControl,
                ): BasisRepair? =
                    if (basicIndex.any { it < model.n }) null else {
                        delegate.refactorizeRepairing(basicIndex, control)
                    }
            }
        },
    )
}
