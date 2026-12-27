package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SpatialBnbIncrementalTest {

    @Test
    fun `incremental sync skips estimator append when branch does not narrow nonlinear operands`() {
        // min w + b s.t. w = x^2, x in [-2, 2], x >= 1, b in {0, 1}, b >= 0.
        // Branching on b does not change x's box, so syncing to child b <= 0 must not re-append estimators.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 1.0, 2.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 4.0),
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning(spatialBoundedObbtMaxColumns = 0),
        )
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected },
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-inc", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NaN,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val rootAppends = it.estimatorAppends
            assertEquals(1L, rootAppends)

            val child = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(2, upper = true, ExactLpNumber.of(0L))),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = 2,
                branchUpper = true,
                branchFraction = 0.5,
                parentLpObjective = 1.0,
                estimate = 1.0,
            )
            val childSync = assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(child, ExecutionControl.Never))
            assertTrue(childSync.localRows.isEmpty())
            assertEquals(rootAppends, it.estimatorAppends)
        }
    }

    @Test
    fun `global convex square tangent survives backtrack across sibling subtrees`() {
        // min w - 2*x s.t. w = x^2, x in [-2, 2]; tangent separated at child survives backtrack to sibling.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, -2.0, 2.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 4.0),
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(-2.0, 1.0, 0.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning(spatialBoundedObbtMaxColumns = 0),
        )
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected },
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-global-tangent", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NaN, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val baseRowCount = it.driver.solver.state.rows.size

            val left = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(2, upper = true, ExactLpNumber.of(0L))),
                localRows = emptyList(), dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null,
                warmBasis = null, branchColumn = 2, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = -2.0, estimate = -2.0,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(left, ExecutionControl.Never))
            val lpLeft = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(left, null, ExecutionControl.Never))
            it.separateNodeCuts(left, lpLeft, ExecutionControl.Never)
            val promoted = it.globalTangentsAdded
            assertTrue(promoted > 0L)

            val right = BnbNode(
                id = 2L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(2, upper = false, ExactLpNumber.of(1L))),
                localRows = emptyList(), dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null,
                warmBasis = null, branchColumn = 2, branchUpper = false, branchFraction = 0.5,
                parentLpObjective = -2.0, estimate = -2.0,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(right, ExecutionControl.Never))
            assertTrue(it.driver.solver.state.rows.size >= baseRowCount + promoted.toInt())
        }
    }

    @Test
    fun `root bounded OBBT tightens nonlinear column bounds before branching`() {
        // x in [0, 10], y in [0, 10], x + y <= 4, x - y <= 0, y <= 2 => LP implies x <= 2.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 10.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 10.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 100.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), upper = 4.0),
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), upper = 0.0),
            SpatialLinearRow(intArrayOf(1), doubleArrayOf(1.0), upper = 2.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, -1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning(spatialBoundedObbtMaxColumns = 4),
        )
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected },
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-obbt", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NaN, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lpRoot = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            it.separateRootCuts(root, lpRoot, ExecutionControl.Never)
            assertTrue(it.boundedObbtTightenings > 0L)
            assertTrue(it.columnUpper(0) <= 2.0 + 1e-4)
        }
    }

    @Test
    fun `incumbent cutoff FBBT narrows bounds and detects cutoff infeasibility`() {
        // min 2*x + y with x in [0, 10], y in [0, 10], y >= 3.
        // Cutoff 7.0 implies 2*x <= 4.0 => x <= 2.0; cutoff 2.0 conflicts because min obj >= 3.0.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 10.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 3.0, 10.0),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(2.0, 1.0)),
        )
        val boxes = arrayOf(RealBox(0.0, 10.0), RealBox(3.0, 10.0))
        val res = assertIs<SpatialPropagationResult.Tightened>(
            SpatialPropagator.propagateNumerical(
                graph = graph,
                boxes = boxes,
                objectiveCutoff = 7.0,
                cutoffMargin = 1e-5,
            ),
        )
        assertTrue(res.usedCutoff)
        assertTrue(boxes[0].upper <= 2.0 + 1e-4)

        val conflictBoxes = arrayOf(RealBox(0.0, 10.0), RealBox(3.0, 10.0))
        val conflict = assertIs<SpatialPropagationResult.Conflict>(
            SpatialPropagator.propagateNumerical(
                graph = graph,
                boxes = conflictBoxes,
                objectiveCutoff = 2.0,
                cutoffMargin = 1e-5,
            ),
        )
        assertTrue(conflict.usedCutoff)
    }

    @Test
    fun `reduced cost fixing tightens bounds in numerical spatial B and B`() {
        // min 10*x + y s.t. x in [0, 5], y in [1, 5]. LP opt is 1 at (0, 1) with reduced cost 10 on x.
        // With cutoff 11.0, gap is 10.0 so x <= 1.0.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 1.0, 5.0),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(10.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected },
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-rcf", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val root = BnbNode(
                id = 0L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NaN, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val rcf = assertIs<BnbPropagationOutcome.Consistent>(
                it.applyReducedCostFixing(root, lp, cutoff = 11.0, stop = ExecutionControl.Never),
            )
            assertTrue(rcf.boundChanges.isNotEmpty())
            assertTrue(it.rcfTightenings > 0L)
            assertTrue(it.columnUpper(0) <= 1.0 + 1e-4)
        }
    }

    @Test
    fun `continuous spatial splits record pseudocost history on real columns`() {
        // min w s.t. w = x * y, x in [-2, 2], y in [-2, 2], x + y >= 1.
        // Non-convex bilinear model requires continuous spatial splits and populates PseudocostStore.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, -2.0, 2.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, -2.0, 2.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, -4.0, 4.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 1.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-5,
            absoluteGap = 1e-4,
            relativeGap = 1e-4,
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x = pt[0]
            val y = pt[1]
            val w = pt[2]
            if (x in -2.0 - 1e-5..2.0 + 1e-5 && y in -2.0 - 1e-5..2.0 + 1e-5 &&
                x + y >= 1.0 - 1e-5 && abs(w - x * y) <= 1e-4
            ) {
                SpatialWitnessOutcome.Accepted(x * y, BigFraction.ofDouble(x * y), pt.copyOf())
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = checker,
                solveContext = LpSolveContext.finite(true, 1e-6),
                sink = SolveStatsSink("test-ps", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 1e-5, tuning = config.tuning))
            val term = engine.run(ExecutionControl.Never)
            val opt = assertIs<BnbTerminal.Optimal>(term)
            assertTrue(abs(opt.objective - (-2.0)) <= 1e-3)
            assertTrue(it.spatialSplits > 0L)
            assertTrue(engine.pseudocosts.hasHistory(0) || engine.pseudocosts.hasHistory(1))
        }
    }

    @Test
    fun `analytic gradients match central finite differences for smooth operators`() {
        val h = 1e-6
        val unaryCases = listOf(
            NonlinearOperator.Square to 1.7,
            NonlinearOperator.Reciprocal to 1.4,
            NonlinearOperator.IntPower(3) to -1.3,
            NonlinearOperator.Sqrt to 2.5,
            NonlinearOperator.Exp to 0.6,
            NonlinearOperator.Log to 2.2,
            NonlinearOperator.Logistic to -0.4,
            NonlinearOperator.Sin to 0.7,
            NonlinearOperator.Cos to 0.7,
            NonlinearOperator.Sinh to 0.5,
            NonlinearOperator.Cosh to 0.5,
            NonlinearOperator.Tanh to 0.5,
        )
        for ((op, x) in unaryCases) {
            val v = NonlinearFunctionTable.forwardNumerical(op, listOf(RealBox.point(x))).midpoint()
            val grad = assertNotNull(NonlinearFunctionTable.analyticGradientNumerical(op, doubleArrayOf(x), v))
            val hi = NonlinearFunctionTable.forwardNumerical(op, listOf(RealBox.point(x + h))).midpoint()
            val lo = NonlinearFunctionTable.forwardNumerical(op, listOf(RealBox.point(x - h))).midpoint()
            val fd = (hi - lo) / (2.0 * h)
            assertTrue(abs(grad[0] - fd) <= 1e-5 * maxOf(1.0, abs(fd)), "Mismatch on $op: ${grad[0]} vs $fd")
        }
        val normOp = NonlinearOperator.EuclideanNorm(2)
        val normArgs = doubleArrayOf(3.0, -4.0)
        val normVal = NonlinearFunctionTable.forwardNumerical(
            normOp, listOf(RealBox.point(3.0), RealBox.point(-4.0)),
        ).midpoint()
        val normGrad = assertNotNull(NonlinearFunctionTable.analyticGradientNumerical(normOp, normArgs, normVal))
        assertTrue(abs(normGrad[0] - 0.6) <= 1e-12)
        assertTrue(abs(normGrad[1] - (-0.8)) <= 1e-12)
    }

    @Test
    fun `objective aware point polish improves objective while staying on nonlinear circle`() {
        // min x + y s.t. x^2 + y^2 = 4, x, y in [-3, 3].
        // Starting near (2, 0) (obj = 2), projected descent slides along the circle toward (-sqrt(2), -sqrt(2)).
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, -3.0, 3.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, -3.0, 3.0),
            SpatialColumnSpec("x2", BnbColumnKind.REAL, 0.0, 9.0),
            SpatialColumnSpec("y2", BnbColumnKind.REAL, 0.0, 9.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), lower = 4.0, upper = 4.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Square, intArrayOf(1), 3, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0, 0.0, 0.0)),
        )
        val polish = SpatialPointPolish(graph, tolerance = 1e-6)
        val start = doubleArrayOf(1.9, 0.5, 3.61, 0.25)
        val polished = assertNotNull(polish.polish(start, ExecutionControl.Never))
        val residual = abs(polished[0] * polished[0] + polished[1] * polished[1] - 4.0)
        assertTrue(residual <= 1e-5, "Polished point left circle: residual=$residual")
        val startObj = start[0] + start[1]
        val endObj = polished[0] + polished[1]
        assertTrue(endObj < startObj - 0.5, "Expected objective descent from $startObj, got $endObj")
        assertTrue(endObj >= -2.0 * sqrt(2.0) - 1e-4)
    }

    @Test
    fun `numerical spatial presolve substitutes exact alias into product and collapses to square`() {
        // x1 = x0, w = x0 * x1, x0 in [-1, 5], x1 in [0, 3] => x0 in [0, 3], w = Square(x0), x1 eliminated.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -1.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, 0.0, 3.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            presolveNumericalSpatialGraph(graph),
        ).graph
        assertEquals(0, reduced.linearRows.size)
        assertEquals(1, reduced.ops.size)
        assertEquals(NonlinearOperator.Square, reduced.ops[0].operator)
        assertEquals(0, reduced.ops[0].arguments[0])
        assertEquals(0.0, reduced.columns[0].lower)
        assertEquals(3.0, reduced.columns[0].upper)
        assertEquals(1, reduced.eliminatedLinearDefs.size)

        val repaired = reduced.repairForwardNumerical(doubleArrayOf(2.0, 0.0, 0.0))
        assertEquals(2.0, repaired[1])
        assertEquals(4.0, repaired[2])
        val ray = reduced.reconstructDirection(doubleArrayOf(1.5, 0.0, 0.0))
        assertEquals(1.5, ray[1])
    }

    @Test
    fun `numerical spatial presolve skips substitution into relative slack linear rows`() {
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -5.0, 5.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(
                columns = intArrayOf(0, 1),
                coefficients = doubleArrayOf(1.0, 1.0),
                lower = 2.0,
                upper = 2.0,
                readsSlack = true,
                exactRowRelTol = requireNotNull(BigFraction.ofDouble(1e-3)),
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = emptyList(),
            objective = null,
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            presolveNumericalSpatialGraph(graph),
        ).graph
        // Substitution into the relative-slack row must be declined, so both rows stay intact.
        assertEquals(2, reduced.linearRows.size)
        assertTrue(reduced.eliminatedLinearDefs.isEmpty())
    }
}
