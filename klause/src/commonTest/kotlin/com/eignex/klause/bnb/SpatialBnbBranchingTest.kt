package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SpatialBnbBranchingTest {
    @Test
    fun `real bound split occurs before finite integer coordinates are pinned`() {
        // Mixed-integer nonlinear problem:
        // x, y in [-2, 2], x - y = 0, w = x * y, w <= -0.5 (infeasible since x*y = x^2 >= 0,
        // yet McCormick on [-2, 2] x [-2, 2] permits w = -0.5 at x = y = 0).
        // Combined with 5 unfixed integer variables z_0..z_4 in [0, 10] with fractional LP point 2*z0 + 2*z1 >= 1:
        // spatial branching splits x or y at 0 without waiting to enumerate 11^5 integer tuples.
        val cols = ArrayList<SpatialColumnSpec>()
        cols.add(real("x", -2.0, 2.0))
        cols.add(real("y", -2.0, 2.0))
        cols.add(real("w", -4.0, -0.5))
        for (i in 0 until 5) {
            cols.add(SpatialColumnSpec("z$i", BnbColumnKind.INTEGER, 0.0, 10.0))
        }
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(intArrayOf(3, 4), doubleArrayOf(2.0, 2.0), lower = 1.0),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        openAdapter(graph, config, rejecting).use {
            val engine = BnbEngine(it, tightPruning)
            val terminal = engine.runSlice(ExecutionControl.Never, sliceNodes = 50L)
            assertIs<BnbTerminal.Infeasible>(terminal)
        }
    }

    @Test
    fun `purely linear real columns are never spatially branched on`() {
        // x in [0, 2] (nonlinear: y = x^2), w in [0, 100] (purely linear real: w >= y + 1).
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 2.0), real("y", 0.0, 4.0), real("w", 0.0, 100.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(2, 1), doubleArrayOf(1.0, -1.0), lower = 1.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(-2.0, 0.0, 1.0)), // min w - 2x = x^2 - 2x + 1 -> min 0 at x=1
        )
        assertTrue(graph.isNonlinearArgument[0])
        assertFalse(graph.isNonlinearArgument[2])
        val tol = 1e-6
        val checker = accepting(exact = false) { (x, y, w) ->
            (w - 2.0 * x).takeIf { x in (-tol)..(2.0 + tol) && w >= y + 1.0 - tol && abs(y - x * x) <= tol }
        }
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = tol,
            optimalityTolerance = OptimalityTolerance(SemanticRational.fromDouble(1e-4)),
        )
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it).run(ExecutionControl.Never))
            assertTrue(abs(opt.objective - 0.0) <= 1e-3, "expected 0.0, got ${opt.objective}")
        }
    }

    @Test
    fun `box beyond the largest finite double is left unresolved without splitting it`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", Double.MAX_VALUE, Double.POSITIVE_INFINITY),
                real("y", 0.0, 1.0),
                SpatialColumnSpec("z", BnbColumnKind.REAL),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = null,
        )

        openAdapter(graph, SpatialBnbConfig(), rejecting).use { adapter ->
            assertIs<BnbTerminal.Stopped>(BnbEngine(adapter).runSlice(ExecutionControl.Never, sliceNodes = 3L))
        }
    }

    @Test
    fun `an integer box should split only where both children are smaller`() {
        assertEquals(3L, integerSplit(RealBox(1.0, 6.0), 3.5))
        assertNull(integerSplit(RealBox(9.3e18, Double.POSITIVE_INFINITY), 1.8e19))
        assertNull(integerSplit(RealBox(1.0, 6.0), 6.0))
    }

    @Test
    fun `integer up branch scales pseudocost by distance to ceiling`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(SpatialColumnSpec("x", BnbColumnKind.INTEGER, 0.0, 10.0)),
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0)),
        )
        val root = rootNode(bound = 0.0, id = 0L, parentLpObjective = Double.NaN)
        val split = BranchSelection.Split(0, 2L, 0.25, 0.0, 0.0, BnbBranchSource.PSEUDOCOST)

        val children = openAdapter(graph, SpatialBnbConfig(numericalMode = true), rejecting).use {
            it.createIntegerChildren(root, split, objective = 2.25)
        }
        val store = PseudocostStore()
        for (child in children) {
            store.observe(child.branchColumn, child.branchUpper, 3.0, child.branchFraction)
        }

        assertEquals(12.0, store.pseudocostDown(0), 1e-12)
        assertEquals(4.0, store.pseudocostUp(0), 1e-12)
    }

    @Test
    fun `integer operand split guards huge bounds without Long wraparound`() {
        val openHuge = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("n", BnbColumnKind.INTEGER, 1e19, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, maxTangentRoundsPerNode = 0)
        val root = rootNode(id = 0L)
        openAdapter(openHuge, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val outcome = adapter.checkPrimalPoint(
                root,
                relaxationOptimum(objective = 0.0, primal = doubleArrayOf(2e19, 0.0)),
                ExecutionControl.Never,
            )
            assertIs<BnbIncumbentCheck.UnresolvedLeaf>(outcome)
        }

        for ((lo, hi, primalVal) in listOf(
            Triple(-6.0e18, 6.0e18, 6.0e18),
            Triple(5.0e18, 6.0e18, 6.0e18),
        )) {
            val boundedHuge = SpatialExpressionGraph(
                columns = listOf(
                    SpatialColumnSpec("n", BnbColumnKind.INTEGER, lo, hi),
                    real("y", 0.0, Double.POSITIVE_INFINITY),
                ),
                linearRows = emptyList(),
                ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
                objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
            )
            openAdapter(boundedHuge, config, rejecting).use { adapter ->
                assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
                val outcome = adapter.checkPrimalPoint(
                    root,
                    relaxationOptimum(objective = 0.0, primal = doubleArrayOf(primalVal, 0.0)),
                    ExecutionControl.Never,
                )
                val branch = assertIs<BnbIncumbentCheck.NeedsBranching>(outcome).branch
                val children = requireNotNull(branch).children
                assertEquals(2, children.size)
                val downBound = children[0].boundChanges.single().bound.value
                val upBound = children[1].boundChanges.single().bound.value
                assertTrue(downBound < upBound, "expected downBound < upBound, got $downBound and $upBound")
            }
        }
    }

    @Test
    fun `non-closing incumbent runs worst-violation spatial branch instead of fallback`() {
        // x1 in [0, 100] (wide, zero violation: y1 = x1^2 at 0 = 0),
        // x2 in [0, 2] (narrow, violated: y2 = 0 != x2^2 = 1 at x2 = 1).
        // Forward repair gives a feasible incumbent at (0, 0, 1, 1) with objective 1.0, which does not close bound 0.0.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x1", 0.0, 100.0),
                real("y1", 0.0, 10_000.0),
                real("x2", 0.0, 2.0),
                real("y2", 0.0, 4.0),
            ),
            linearRows = emptyList(),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1),
                SpatialOpNode(1, NonlinearOperator.Square, intArrayOf(2), 3),
            ),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, maxTangentRoundsPerNode = 0)
        val checker = accepting { pt ->
            val ok = abs(pt[1] - pt[0] * pt[0]) <= 1e-6 && abs(pt[3] - pt[2] * pt[2]) <= 1e-6
            if (ok) pt[3] else null
        }
        val root = rootNode(id = 0L)
        openAdapter(graph, config, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val check = adapter.checkPrimalPoint(
                root,
                relaxationOptimum(objective = 0.0, primal = doubleArrayOf(0.0, 0.0, 1.0, 0.0)),
                ExecutionControl.Never,
            )
            val feasible = assertIs<BnbIncumbentCheck.Feasible>(check)
            assertFalse(feasible.canCloseLeaf)
            val followUp = assertIs<BnbIncumbentCheck.NeedsBranching>(feasible.followUp)
            assertEquals(2, requireNotNull(followUp.branch).column)
        }
    }

    @Test
    fun `syncToNode retains FBBT discrete pins on PropagationSession for child nodes`() {
        val problem = intProblem(arrayOf(IntDomain(0, 10), IntDomain(0, 10)))
        val session = PropagationSession(problem.bake(), ExecutionControl.Never)
        // x0 in [0, 10] (intVar 0), x1 in [0, 10] (intVar 1), real y in [0, 4] with y = x0^2 -> FBBT tightens x0 <= 2.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("x0", BnbColumnKind.INTEGER, 0.0, 10.0, intVarId = 0),
                SpatialColumnSpec("x1", BnbColumnKind.INTEGER, 0.0, 10.0, intVarId = 1),
                real("y", 0.0, 4.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2)),
            objective = null,
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        val child = BnbNode(
            id = 1L, parent = root, depth = 1,
            boundChanges = listOf(BnbBoundChange(1, upper = true, ExactLpNumber.of(5L))),
            localRows = emptyList(),
            dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
            branchColumn = 1, branchUpper = true, branchFraction = 0.5,
            parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
        )
        openAdapter(graph, config, rejecting, session = session).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            assertEquals(2L, session.intDomain(0).max)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            assertEquals(2L, session.intDomain(0).max)
        }
    }

    @Test
    fun `spatial integer branching above 2 to the 53 shrinks both children`() {
        val base = 1L shl 53
        val exactLo = BigFraction.ofLong(base + 1L)
        val exactHi = BigFraction.ofLong(base + 2L)
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec(
                    name = "x",
                    kind = BnbColumnKind.INTEGER,
                    lower = exactLo.toOutwardLowerDouble(),
                    upper = exactHi.toOutwardUpperDouble(),
                    exactLower = exactLo,
                    exactUpper = exactHi,
                ),
                real("y", 0.0, 1e35),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val root = rootNode(id = 0L)
        val lpAtRoundedLower = relaxationOptimum(0.0, doubleArrayOf(base.toDouble(), 0.0))
        openAdapter(graph, SpatialBnbConfig(numericalMode = true), rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))

            val check = assertIs<BnbIncumbentCheck.NeedsBranching>(
                adapter.checkPrimalPoint(root, lpAtRoundedLower, ExecutionControl.Never),
            )
            val branch = requireNotNull(check.branch)
            assertEquals(2, branch.children.size)
            val downBound = branch.children[0].boundChanges.single()
            val upBound = branch.children[1].boundChanges.single()
            assertTrue(downBound.upper)
            assertFalse(upBound.upper)
            assertEquals(exactLo, downBound.bound.value)
            assertEquals(exactHi, upBound.bound.value)

            val fallback = requireNotNull(adapter.fallbackBranch(root, lpAtRoundedLower, ExecutionControl.Never))
            assertEquals(exactLo, fallback.children[0].boundChanges.single().bound.value)
            assertEquals(exactHi, fallback.children[1].boundChanges.single().bound.value)

            val fixedChild = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = branch.children[0].boundChanges, localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = 0, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = 0.0, estimate = 0.0,
            )
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(fixedChild, ExecutionControl.Never))
            assertNull(adapter.fallbackBranch(fixedChild, lpAtRoundedLower, ExecutionControl.Never))
        }
    }

    @Test
    fun `spatial branching splits finite box whose width overflows double`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", -1e308, 1e308),
                real("z", 0.0, 10.0),
                real("y", -1e308, 1e308),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val root = rootNode(id = 0L)
        val lpPoint = relaxationOptimum(0.0, doubleArrayOf(0.0, 5.0, 1.0))
        openAdapter(graph, SpatialBnbConfig(numericalMode = true), rejecting).use { adapter ->
            adapter.attachPseudocosts(PseudocostStore())
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))

            val check = assertIs<BnbIncumbentCheck.NeedsBranching>(
                adapter.checkPrimalPoint(root, lpPoint, ExecutionControl.Never),
            )
            val branch = requireNotNull(check.branch)
            assertEquals(0, branch.column)
            assertEquals(2, branch.children.size)
            val pivot = branch.children[0].boundChanges.single().bound.value.toDouble()
            assertTrue(pivot.isFinite() && pivot > -1e308 && pivot < 1e308, "expected interior pivot, got $pivot")

            val fallback = requireNotNull(adapter.fallbackBranch(root, lpPoint, ExecutionControl.Never))
            assertEquals(0, fallback.column)
            val fallbackPivot = fallback.children[0].boundChanges.single().bound.value.toDouble()
            assertTrue(
                fallbackPivot.isFinite() && fallbackPivot > -1e308 && fallbackPivot < 1e308,
                "expected interior fallback pivot, got $fallbackPivot",
            )
        }
    }
}
