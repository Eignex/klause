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
    fun `incremental sync closes mixed integer square model cleanly without re-appending on unchanged branch`() {
        // min w + b s.t. w = x^2, x in [1, 2], b in {0, 1}, x + b >= 1.5.
        // Optimum: x = 1, b = 1 -> 2.0 (or x = 1.5, b = 0 -> 2.25).
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 1.0, 2.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 4.0),
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), lower = 1.5),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            absoluteGap = 1e-5,
            relativeGap = 1e-5,
            tuning = BnbTuning(spatialBoundedObbtMaxColumns = 0),
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x = pt[0]
            val w = pt[1]
            val b = pt[2]
            val bOk = abs(b) <= 1e-6 || abs(b - 1.0) <= 1e-6
            if (bOk && x in 1.0 - 1e-6..2.0 + 1e-6 && x + b >= 1.5 - 1e-6 && abs(w - x * x) <= 1e-5) {
                val obj = x * x + b
                SpatialWitnessOutcome.Accepted(obj, BigFraction.ofDouble(obj), pt.copyOf())
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = checker,
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-inc", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val opt = assertIs<BnbTerminal.Optimal>(
                BnbEngine(it, BnbConfig(boundPruningTolerance = 1e-6, tuning = config.tuning))
                    .run(ExecutionControl.Never),
            )
            assertTrue(abs(opt.objective - 2.0) <= 1e-4)
            assertTrue(opt.dualBound <= 2.0 + 1e-4)
            assertTrue(opt.dualBound >= 2.0 - 1e-3)
        }
    }

    @Test
    fun `global convex square tangent tightens sibling LP bound after backtrack`() {
        // min w - 2*x s.t. w = x^2, x in [-2, 2], b in {0, 1}.
        // A tangent separated on the left child (b = 0) must stay active on the right sibling (b = 1)
        // so the sibling's initial LP relaxation already achieves the tightened dual bound.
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
            val lpRoot = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))

            val left = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(2, upper = true, ExactLpNumber.of(0L))),
                localRows = emptyList(), dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null,
                warmBasis = null, branchColumn = 2, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = lpRoot.objective, estimate = lpRoot.objective,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(left, ExecutionControl.Never))
            val lpLeft = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(left, null, ExecutionControl.Never))
            val sepLeft = assertIs<BnbNodeLpResult.Optimal>(it.separateNodeCuts(left, lpLeft, ExecutionControl.Never))
            assertTrue(sepLeft.certifiedBound > lpLeft.certifiedBound + 1e-3)

            val right = BnbNode(
                id = 2L, parent = root, depth = 1,
                boundChanges = listOf(BnbBoundChange(2, upper = false, ExactLpNumber.of(1L))),
                localRows = emptyList(), dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null,
                warmBasis = null, branchColumn = 2, branchUpper = false, branchFraction = 0.5,
                parentLpObjective = lpRoot.objective, estimate = lpRoot.objective,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(right, ExecutionControl.Never))
            val lpRight = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(right, null, ExecutionControl.Never))
            assertTrue(lpRight.certifiedBound >= sepLeft.certifiedBound - 1e-4)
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
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                it.separateRootCuts(root, lpRoot, ExecutionControl.Never),
            )
            assertTrue(it.columnUpper(0) <= 2.0 + 1e-4)
            assertTrue(tightened.certifiedBound >= -4.0 - 1e-3)
        }
    }

    @Test
    fun `incumbent cutoff FBBT narrows bounds and preserves cutoff provenance on linear row conflict`() {
        // min 2*x + y with x in [0, 10], y in [3, 10], and linear row x + z >= 5 with z in [0, 2].
        // Cutoff 7.0 implies 2*x <= 4.0 => x <= 2.0, which then contradicts x + z >= 5 since z <= 2.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 10.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 3.0, 10.0),
            SpatialColumnSpec("z", BnbColumnKind.REAL, 0.0, 2.0),
        )
        val graphNoRow = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(2.0, 1.0, 0.0)),
        )
        val boxes = arrayOf(RealBox(0.0, 10.0), RealBox(3.0, 10.0), RealBox(0.0, 2.0))
        val res = assertIs<SpatialPropagationResult.Tightened>(
            SpatialPropagator.propagateNumerical(
                graph = graphNoRow,
                boxes = boxes,
                objectiveCutoff = 7.0,
                cutoffMargin = 1e-5,
            ),
        )
        assertTrue(res.usedCutoff)
        assertTrue(boxes[0].upper <= 2.0 + 1e-4)

        val graphWithRow = SpatialExpressionGraph(
            columns = cols,
            linearRows = listOf(SpatialLinearRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), lower = 5.0)),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(2.0, 1.0, 0.0)),
        )
        val conflictBoxes = arrayOf(RealBox(0.0, 10.0), RealBox(3.0, 10.0), RealBox(0.0, 2.0))
        val conflict = assertIs<SpatialPropagationResult.Conflict>(
            SpatialPropagator.propagateNumerical(
                graph = graphWithRow,
                boxes = conflictBoxes,
                objectiveCutoff = 7.0,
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
            assertTrue(it.columnUpper(0) <= 1.0 + 1e-4)
            assertEquals(11.0, rcf.dualBoundCap)
            // Re-syncing the paused root must retain the reduced-cost cutoff cap while its LP bounds stand.
            val resumed = assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            assertEquals(11.0, resumed.dualBoundCap)
        }
    }

    @Test
    fun `continuous spatial splits record pseudocost history on real columns`() {
        // min -w s.t. w = x * y, x + y = 0, x in [-1, 1], y in [-1, 1].
        // True optimum is 0 at (0, 0, 0), whereas root McCormick gives -1 at (0, 0, 1) even after OBBT,
        // forcing continuous spatial splits and populating PseudocostStore on x or y.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, -1.0, 1.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, -1.0, 1.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, -1.0, 1.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 0.0),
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
            feasibilityTolerance = 1e-5,
            absoluteGap = 1e-4,
            relativeGap = 1e-4,
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x = pt[0]
            val y = pt[1]
            val w = pt[2]
            if (x in -1.0 - 1e-5..1.0 + 1e-5 && y in -1.0 - 1e-5..1.0 + 1e-5 &&
                abs(x + y) <= 1e-5 && abs(w - x * y) <= 1e-4
            ) {
                SpatialWitnessOutcome.Accepted(-w, BigFraction.ofDouble(-w), pt.copyOf())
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
            assertTrue(abs(opt.objective) <= 1e-3)
            assertTrue(engine.pseudocosts.hasHistory(0) || engine.pseudocosts.hasHistory(1))
        }
    }

    @Test
    fun `root bounded OBBT appends guarded rows activated by FBBT tightening`() {
        // x in [0, 10], y in [0, 10], x + y <= 4, x - y <= 0, y <= 2 => OBBT proves x <= 2.
        // Linear row x + 4*b >= 3 then forces binary b = 1 in FBBT, activating guarded row b => z >= 5.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 10.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 10.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 100.0),
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0),
            SpatialColumnSpec("z", BnbColumnKind.REAL, 0.0, 10.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), upper = 4.0),
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), upper = 0.0),
            SpatialLinearRow(intArrayOf(1), doubleArrayOf(1.0), upper = 2.0),
            SpatialLinearRow(intArrayOf(0, 3), doubleArrayOf(1.0, 4.0), lower = 3.0),
        )
        val guarded = listOf(
            SpatialGuardedRow(
                activatorColumn = 3,
                activeWhenTrue = true,
                row = SpatialLinearRow(intArrayOf(4), doubleArrayOf(1.0), lower = 5.0),
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            guardedRows = guarded,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 0.0, 1.0)),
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
                sink = SolveStatsSink("test-obbt-guard", LpRoute.STANDALONE),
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
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                it.separateRootCuts(root, lpRoot, ExecutionControl.Never),
            )
            assertTrue(it.columnLower(3) >= 0.5)
            assertTrue(tightened.certifiedBound >= 5.0 - 1e-4)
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

        // Quotient, Atan2, and Acosh derivatives must avoid intermediate overflow on large finite arguments.
        val qGrad = assertNotNull(
            NonlinearFunctionTable.analyticGradientNumerical(
                NonlinearOperator.Quotient,
                doubleArrayOf(1e200, 2e200),
                0.5,
            ),
        )
        assertTrue(qGrad[0] > 0.0 && qGrad[0].isFinite())
        assertTrue(qGrad[1] < 0.0 && qGrad[1].isFinite())
        assertTrue(abs(qGrad[1] - (-0.25e-200)) <= 1e-212)

        val atan2Grad = assertNotNull(
            NonlinearFunctionTable.analyticGradientNumerical(
                NonlinearOperator.Atan2(),
                doubleArrayOf(1e200, 1e200),
                0.7853981633974483,
            ),
        )
        assertTrue(abs(atan2Grad[0] - 5e-201) <= 1e-212)
        assertTrue(abs(atan2Grad[1] - (-5e-201)) <= 1e-212)

        val acoshGrad = assertNotNull(
            NonlinearFunctionTable.analyticGradientNumerical(
                NonlinearOperator.Acosh,
                doubleArrayOf(1e200),
                461.210285,
            ),
        )
        assertTrue(abs(acoshGrad[0] - 1e-200) <= 1e-212)
    }

    @Test
    fun `objective aware point polish improves objective while staying on nonlinear circle`() {
        // min x + y s.t. x^2 + y^2 = 4, x, y in [-3, 3].
        // Projected descent slides along the circle to a strictly better objective than feasibility-only polish.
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
        val start = doubleArrayOf(1.9, 0.5, 3.61, 0.25)
        val feasOnly = assertNotNull(
            SpatialPointPolish(graph, tolerance = 1e-6, tuning = BnbTuning(polishObjectiveSteps = 0))
                .polish(start, ExecutionControl.Never),
        )
        val polished = assertNotNull(
            SpatialPointPolish(graph, tolerance = 1e-6).polish(start, ExecutionControl.Never),
        )
        val residual = abs(polished[0] * polished[0] + polished[1] * polished[1] - 4.0)
        assertTrue(residual <= 1e-5, "Polished point left circle: residual=$residual")
        val feasOnlyObj = feasOnly[0] + feasOnly[1]
        val endObj = polished[0] + polished[1]
        assertTrue(endObj < feasOnlyObj - 0.25, "Expected objective descent below $feasOnlyObj, got $endObj")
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
            SpatialNumericalPresolve.presolve(graph),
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
    fun `numerical spatial presolve respects absolute row tolerance when substitution empties a row`() {
        // x0 = x1 together with x0 - x1 >= 2^-20 under absolute tolerance 2^-10 is tolerance-feasible.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -5.0, 5.0),
        )
        val smallBound = 1.0 / (1L shl 20).toDouble()
        val absTol = 1.0 / (1L shl 10).toDouble()
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(
                columns = intArrayOf(0, 1),
                coefficients = doubleArrayOf(1.0, -1.0),
                lower = smallBound,
                upper = Double.POSITIVE_INFINITY,
                readsSlack = true,
                exactRowAbsTol = requireNotNull(BigFraction.ofDouble(absTol)),
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = emptyList(),
            objective = null,
        )
        assertIs<SpatialNumericalPresolveResult.Reduced>(SpatialNumericalPresolve.presolve(graph))
    }

    @Test
    fun `numerical spatial presolve does not create self referential op on exp equality`() {
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL),
            SpatialColumnSpec("y", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Exp, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = null,
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(0, reduced.ops[0].arguments[0])
        assertEquals(1, reduced.ops[0].result)
    }

    @Test
    fun `numerical spatial presolve forces guard inactive when alias makes guarded row contradictory`() {
        // x0 = x1 and b => x0 - x1 >= 1 forces b = 0; if b = 1, presolve proves infeasibility.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0),
        )
        val eqRow = SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0)
        val guarded = SpatialGuardedRow(
            activatorColumn = 2,
            activeWhenTrue = true,
            row = SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 1.0),
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(
                SpatialExpressionGraph(cols, listOf(eqRow), emptyList(), null, listOf(guarded)),
            ),
        ).graph
        assertEquals(0.0, reduced.columns[2].lower)
        assertEquals(0.0, reduced.columns[2].upper)

        val forcedCols = listOf(
            cols[0],
            cols[1],
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 1.0, 1.0),
        )
        assertIs<SpatialNumericalPresolveResult.Infeasible>(
            SpatialNumericalPresolve.presolve(
                SpatialExpressionGraph(forcedCols, listOf(eqRow), emptyList(), null, listOf(guarded)),
            ),
        )
    }

    @Test
    fun `retired products reconstruct before eliminated linear aliases`() {
        // w = x * y (retired product), z = w (eliminated linear alias).
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 25.0),
            SpatialColumnSpec("z", BnbColumnKind.REAL, 0.0, 0.0),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = emptyList(),
            objective = null,
            eliminatedProducts = listOf(Triple(0, 1, 2)),
            eliminatedLinearDefs = listOf(EliminatedLinearDef(3, intArrayOf(2), doubleArrayOf(1.0), 0.0)),
        )
        val repaired = graph.repairForwardNumerical(doubleArrayOf(2.0, 3.0, 0.0, 0.0))
        assertEquals(6.0, repaired[2])
        assertEquals(6.0, repaired[3])

        val build = SpatialBnbGraphBuild(
            graph = graph, boolOffset = 0, intOffset = 0, realOffset = 0,
            sourceBoolCount = 0, sourceIntCount = 0, sourceRealCount = 4,
        )
        val sample = assertNotNull(build.toSample(doubleArrayOf(2.0, 3.0, 0.0, 0.0), 1e-6))
        assertEquals(6.0, sample.approximateRealValue(2))
        assertEquals(6.0, sample.approximateRealValue(3))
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
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(2, reduced.linearRows.size)
        assertTrue(reduced.eliminatedLinearDefs.isEmpty())
    }

    @Test
    fun `numerical spatial presolve preserves free objective epigraph column for direct convex qp`() {
        // min obj s.t. obj - x^2 + 2 x = 0, x in [0, 5], obj free.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("s", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("obj", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(2.0, -1.0, 1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertTrue(!reduced.columns[2].lower.isFinite() && !reduced.columns[2].upper.isFinite())
        val qp = assertNotNull(trySolveDirectNumericalConvexQp(reduced, 1e-7, ExecutionControl.Never))
        assertTrue(abs(qp.primalObjective - (-1.0)) <= 1e-4)
    }

    @Test
    fun `numerical spatial presolve omits unrepresentable huge fbbt bounds from column specs`() {
        // y = exp(x), x - y = 0, x >= 0, y >= 0: FBBT drives bounds past 1e100, so presolve must not
        // write unrepresentable LP bounds into the graph before spatial B&B opens.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Exp, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(columns = cols, linearRows = rows, ops = ops, objective = null)
        val res = SpatialNumericalPresolve.presolve(graph)
        if (res is SpatialNumericalPresolveResult.Reduced) {
            assertNotNull(res.graph.buildBaseLpModelWithRows())
        }
    }

    @Test
    fun `numerical spatial presolve preserves guard fixing on retained alias activator`() {
        // b in {0, 1}, x real in [0, 1], x = b, guarded: b => x - b >= 1.
        // Alias elimination forces b = 0 and must not overwrite that fixing with b's pre-guard bounds.
        val cols = listOf(
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0, boolVarId = 0),
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 1.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val guarded = listOf(
            SpatialGuardedRow(
                activatorColumn = 0,
                activeWhenTrue = true,
                row = SpatialLinearRow(intArrayOf(1, 0), doubleArrayOf(1.0, -1.0), lower = 1.0),
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = emptyList(),
            objective = null,
            guardedRows = guarded,
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(0.0, reduced.columns[0].lower)
        assertEquals(0.0, reduced.columns[0].upper)
        assertTrue(reduced.guardedRows.isEmpty())
    }

    @Test
    fun `spatial lp rounding dive finds a feasible miqp incumbent at root when naive rounding fails`() {
        // min w0 + w1 + w2 + 0.1 * p s.t. b0 + b1 + b2 = 1, b_i in {0, 1}, w_i = b_i^2,
        // x in [0, 2], x >= 1 + b1, p = x * b0.
        // The continuous relaxation prefers b0 = b1 = b2 = 1/3, where independent rounding gives (0, 0, 0).
        val cols = listOf(
            SpatialColumnSpec("b0", BnbColumnKind.BOOLEAN, 0.0, 1.0),
            SpatialColumnSpec("b1", BnbColumnKind.BOOLEAN, 0.0, 1.0),
            SpatialColumnSpec("b2", BnbColumnKind.BOOLEAN, 0.0, 1.0),
            SpatialColumnSpec("w0", BnbColumnKind.REAL, 0.0, 1.0),
            SpatialColumnSpec("w1", BnbColumnKind.REAL, 0.0, 1.0),
            SpatialColumnSpec("w2", BnbColumnKind.REAL, 0.0, 1.0),
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 2.0),
            SpatialColumnSpec("p", BnbColumnKind.REAL, 0.0, 2.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), lower = 1.0, upper = 1.0),
            SpatialLinearRow(intArrayOf(6, 1), doubleArrayOf(1.0, -1.0), lower = 1.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 3, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Square, intArrayOf(1), 4, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(2), 5, readsSlack = false),
            SpatialOpNode(3, NonlinearOperator.Product, intArrayOf(6, 0), 7, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 0.0, 0.1)),
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val b0 = pt[0]
            val b1 = pt[1]
            val b2 = pt[2]
            val intsOk = listOf(b0, b1, b2).all { abs(it) <= 1e-6 || abs(it - 1.0) <= 1e-6 }
            val eqOk = abs(b0 + b1 + b2 - 1.0) <= 1e-6
            val x = pt[6]
            val linOk = x in -1e-6..2.0 + 1e-6 && x - b1 >= 1.0 - 1e-6
            val opsOk = abs(pt[3] - b0 * b0) <= 1e-5 && abs(pt[4] - b1 * b1) <= 1e-5 &&
                abs(pt[5] - b2 * b2) <= 1e-5 && abs(pt[7] - x * b0) <= 1e-5
            if (intsOk && eqOk && linOk && opsOk) {
                val obj = b0 * b0 + b1 * b1 + b2 * b2 + 0.1 * x * b0
                SpatialWitnessOutcome.Accepted(obj, BigFraction.ofDouble(obj), pt.copyOf())
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            absoluteGap = 1e-5,
            relativeGap = 1e-5,
            tuning = BnbTuning(spatialBoundedObbtMaxColumns = 0),
        )
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = checker,
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-spatial-dive", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 1e-6, tuning = config.tuning))
            engine.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L)
            assertTrue(engine.incumbentObjective.isFinite())
            assertTrue(engine.incumbentObjective <= 1.1 + 1e-4)
        }
    }

    @Test
    fun `deferred non root bilinear estimators and sibling backtracks close nonconvex qp to optimum`() {
        // min -w s.t. w = x * y, x in [0, 2], y in [0, 2], x + y <= 2.5.
        // Optimum: x = y = 1.25 -> w = 1.5625, objective = -1.5625.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 2.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 2.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 4.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), upper = 2.5),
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
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x = pt[0]
            val y = pt[1]
            val w = pt[2]
            if (x in -1e-6..2.0 + 1e-6 && y in -1e-6..2.0 + 1e-6 &&
                x + y <= 2.5 + 1e-6 && abs(w - x * y) <= 1e-5
            ) {
                val obj = -x * y
                SpatialWitnessOutcome.Accepted(obj, BigFraction.ofDouble(obj), pt.copyOf())
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            absoluteGap = 1e-4,
            relativeGap = 1e-4,
            tuning = BnbTuning(spatialBoundedObbtMaxColumns = 0),
        )
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = checker,
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = SolveStatsSink("test-deferred-bilinear", LpRoute.STANDALONE),
            ),
        )
        adapter.use {
            val opt = assertIs<BnbTerminal.Optimal>(
                BnbEngine(
                    it,
                    BnbConfig(
                        boundPruningTolerance = 1e-6,
                        preIncumbentPlungeLimit = config.tuning.spatialPreIncumbentPlungeLimit,
                        dfsTieBreak = true,
                        tuning = config.tuning,
                    ),
                ).run(ExecutionControl.Never),
            )
            assertEquals(-1.5625, opt.objective, 1e-3)
            assertTrue(opt.dualBound <= -1.5625 + 1e-3)
            assertTrue(opt.dualBound >= -1.5625 - 1e-3)
        }
    }
}
