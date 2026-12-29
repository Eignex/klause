package com.eignex.klause.bnb

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactEntries
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbEngineNodeSyncTest {
    @Test
    fun `node carries real column box updates and local linear rows before warm started LP solve`() {
        // Minimize -x_0 (real in [0, 4]) subject to x_0 <= 4, with a local row x_0 <= 1.5 and box [0.5, 2.0].
        numericalDriver(boxedRealModel()).use { driver ->
            val root = rootNode()
            val rootRes = driver.assertOptimum(-4.0, root, null)

            val child = childNode(
                id = 2L, parent = root, warm = rootRes, localRow = ExactLpNumber.ofIeee(1.5),
                boundChanges = listOf(
                    BnbBoundChange(0, upper = false, ExactLpNumber.ofIeee(0.5)),
                    BnbBoundChange(0, upper = true, ExactLpNumber.ofIeee(2.0)),
                ),
            )
            driver.assertOptimum(-1.5, child, child.warmBasis)

            // Switching back to root pops both the real box update and the local linear row.
            driver.assertOptimum(-4.0, root, rootRes.basis)
        }
    }

    @Test
    fun `driver syncs across sibling tree jump that pops and re pushes local linear rows`() {
        numericalDriver(boxedRealModel()).use { driver ->
            val root = rootNode()
            val rootRes = driver.assertOptimum(-4.0, root, null)

            // Same caller row id reused on two siblings -> driver must re-stamp monotonic ids on re-push.
            val b1 = childNode(id = 2L, parent = root, warm = rootRes, localRow = ExactLpNumber.ofIeee(1.5))
            val b2 = childNode(id = 3L, parent = root, warm = rootRes, localRow = ExactLpNumber.ofIeee(2.5))
            driver.assertOptimum(-1.5, b1, b1.warmBasis)

            // Jump B1 -> B2 pops the row of B1 and pushes the row of B2 (same caller id).
            driver.assertOptimum(-2.5, b2, b2.warmBasis)

            // Jump back B2 -> B1 re-pushes the row of B1.
            driver.assertOptimum(-1.5, b1, b1.warmBasis)
        }
    }

    @Test
    fun `interrupted node rows leave no partial batch on the driver`() {
        fun variable(upper: Long) = ExactLpColumn(
            ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.of(upper))),
            integral = false,
        )
        val slack = exactColumn(0L, integral = false)
        val model = exactModel(
            listOf(variable(4L), variable(4L), slack),
            matrix = List(2) { exactEntries(1L) },
            rhs = longArrayOf(8L),
            objective = ExactLpObjective(List(3) { ExactLpNumber.of(if (it < 2) -1L else 0L) }),
        )
        val rows = List(2) { column ->
            BnbLocalRow(upperRow(id = 100L, column = column, rhs = ExactLpNumber.of(column + 1L)))
        }
        val root = rootNode()
        var polls = 0
        do {
            var remaining = polls++
            val applied = numericalDriver(model).use { driver ->
                assertEquals(true, driver.syncTo(root))
                requireNotNull(driver.solveCurrentFloat(root, null, ExecutionControl.Never).second)
                val outcome = driver.applyNodeEdits(emptyList(), rows, ExecutionControl { remaining-- <= 0 })
                assertEquals(if (outcome == true) 3 else 1, driver.solver.state.rows.activeCount)
                if (outcome == true) {
                    val (_, bounded) = driver.solveCurrentFloat(root, null, ExecutionControl.Never)
                    assertEquals(-3.0, requireNotNull(bounded).objective, 1e-6)
                }
                outcome
            }
        } while (applied != true)
    }

    @Test
    fun `interrupted compaction after pop does not leave recorded path ahead of solver`() {
        val model = boxedRealModel()
        val root = rootNode()
        numericalDriver(model).use { driver ->
            val rootLp = driver.assertOptimum(-4.0, root, warm = null)
            val childA = childNode(
                id = 2L,
                parent = root,
                warm = rootLp,
                localRow = ExactLpNumber.of(1L),
                boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(2L))),
            )
            val childB = childNode(
                id = 3L,
                parent = root,
                warm = rootLp,
                localRow = ExactLpNumber.of(3L),
            )
            val descendantA = BnbNode(
                id = 4L,
                parent = childA,
                depth = 2,
                boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(3L))),
                localRows = emptyList(),
                dualBound = -4.0,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = -1.0,
                estimate = -1.0,
            )

            driver.assertOptimum(-1.0, childA, warm = rootLp.basis)
            assertEquals(1, driver.solver.state.depth)

            val stopAfterPop = ExecutionControl { driver.solver.state.depth == 0 }
            assertNull(driver.syncTo(childB, stop = stopAfterPop))
            assertEquals(0, driver.solver.state.depth)
            assertEquals(1, driver.syncedPathSize)

            driver.assertOptimum(-1.0, descendantA, warm = null)
        }
    }

    @Test
    fun `path transition handles deep descent sibling switch ancestor jump and cross subtree move`() {
        fun link(id: Long, parent: BnbNode) = BnbNode(
            id = id, parent = parent, depth = parent.depth + 1,
            boundChanges = emptyList(), localRows = emptyList(),
            dualBound = 0.0, exactDualBound = null, warmBasis = null,
            branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
            parentLpObjective = 0.0, estimate = 0.0,
        )
        val chain = ArrayList<BnbNode>(2_001)
        var cursor = rootNode(id = 0L)
        chain.add(cursor)
        for (depth in 1..2_000) {
            cursor = link(depth.toLong(), cursor)
            chain.add(cursor)
        }
        val currentPath = ArrayList<BnbNode>()
        val pending = ArrayList<BnbNode>()

        for (i in chain.indices) {
            assertEquals(i, computePathTransition(currentPath, chain[i], pending))
            assertEquals(listOf(chain[i]), pending)
            currentPath.add(chain[i])
        }

        assertEquals(chain.size, computePathTransition(currentPath, chain.last(), pending))
        assertTrue(pending.isEmpty())

        val deepSibling = link(5_000L, chain[1_999])
        assertEquals(2_000, computePathTransition(currentPath, deepSibling, pending))
        assertEquals(listOf(deepSibling), pending)

        assertEquals(501, computePathTransition(currentPath, chain[500], pending))
        assertTrue(pending.isEmpty())

        val branch1 = link(5_001L, chain[500])
        val branch2 = link(5_002L, branch1)
        assertEquals(501, computePathTransition(currentPath, branch2, pending))
        assertEquals(listOf(branch2, branch1), pending)

        val otherRoot = rootNode(id = 9_999L)
        assertEquals(0, computePathTransition(currentPath, otherRoot, pending))
        assertEquals(listOf(otherRoot), pending)
    }

    @Test
    fun `interrupted branch replay retracts partial pins before resuming the same child`() {
        val session = PropagationSession(intProblem(arrayOf(IntDomain(0, 10))).bake(), ExecutionControl.Never)
        val root = rootNode()
        val child = BnbNode(
            id = 2L, parent = root, depth = 1,
            boundChanges = listOf(
                BnbBoundChange(0, upper = false, ExactLpNumber.of(3L)),
                BnbBoundChange(0, upper = true, ExactLpNumber.of(6L)),
            ),
            localRows = emptyList(), dualBound = -10.0, exactDualBound = null, warmBasis = null,
            branchColumn = 0, branchUpper = true, branchFraction = 0.5, parentLpObjective = -10.0, estimate = -10.0,
        )
        var interrupt = true
        val trail = BnbCpTrail(session, rootLevel = 0) { step ->
            for (change in step.boundChanges) {
                if (!session.pinIntBound(change.column, change)) return@BnbCpTrail false
                if (interrupt) return@BnbCpTrail null
            }
            true
        }

        assertNull(trail.syncTo(child, ExecutionControl.Never))
        assertEquals(0L, session.intDomain(0).min)
        interrupt = false
        assertEquals(true, trail.syncTo(child, ExecutionControl.Never))
        assertEquals(3L, session.intDomain(0).min)
        assertEquals(6L, session.intDomain(0).max)
    }

    @Test
    fun `cp trail and lp driver stay synchronized across descent sibling switch and backtrack`() {
        val problem = intProblem(arrayOf(IntDomain(0, 10))).bake()
        val session = PropagationSession(problem, ExecutionControl.Never)
        val trail = BnbCpTrail(session, rootLevel = 0) { step ->
            for (change in step.boundChanges) {
                if (!session.pinIntBound(change.column, change)) return@BnbCpTrail false
            }
            true
        }
        val model = exactModel(
            listOf(exactColumn(0L, 10L), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(10L),
            costs = longArrayOf(-1L, 0L),
        )
        val root = rootNode(id = 0L)
        val left = BnbNode(
            id = 1L, parent = root, depth = 1,
            boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(6L))),
            localRows = emptyList(), dualBound = -10.0, exactDualBound = null, warmBasis = null,
            branchColumn = 0, branchUpper = true, branchFraction = 0.5, parentLpObjective = -10.0, estimate = -10.0,
        )
        val leftChild = BnbNode(
            id = 2L, parent = left, depth = 2,
            boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(3L))),
            localRows = emptyList(), dualBound = -6.0, exactDualBound = null, warmBasis = null,
            branchColumn = 0, branchUpper = true, branchFraction = 0.5, parentLpObjective = -6.0, estimate = -6.0,
        )
        val right = BnbNode(
            id = 3L, parent = root, depth = 1,
            boundChanges = listOf(BnbBoundChange(0, upper = false, ExactLpNumber.of(7L))),
            localRows = emptyList(), dualBound = -10.0, exactDualBound = null, warmBasis = null,
            branchColumn = 0, branchUpper = false, branchFraction = 0.5, parentLpObjective = -10.0, estimate = -10.0,
        )
        numericalDriver(model).use { driver ->
            assertEquals(true, trail.syncTo(root, ExecutionControl.Never))
            assertEquals(10L, session.intDomain(0).max)
            driver.assertOptimum(-10.0, root, warm = null)

            assertEquals(true, trail.syncTo(left, ExecutionControl.Never))
            assertEquals(6L, session.intDomain(0).max)
            driver.assertOptimum(-6.0, left, warm = null)
            assertEquals(1, driver.lastSharedNodes)

            assertEquals(true, trail.syncTo(leftChild, ExecutionControl.Never))
            assertEquals(3L, session.intDomain(0).max)
            driver.assertOptimum(-3.0, leftChild, warm = null)
            assertEquals(2, driver.lastSharedNodes)

            assertEquals(true, trail.syncTo(right, ExecutionControl.Never))
            assertEquals(7L, session.intDomain(0).min)
            assertEquals(10L, session.intDomain(0).max)
            driver.assertOptimum(-10.0, right, warm = null)
            assertEquals(1, driver.lastSharedNodes)

            assertEquals(true, trail.syncTo(root, ExecutionControl.Never))
            assertEquals(0L, session.intDomain(0).min)
            assertEquals(10L, session.intDomain(0).max)
            driver.assertOptimum(-10.0, root, warm = null)
            assertEquals(1, driver.lastSharedNodes)
        }
    }

    // Minimize -x_0 (real in [0, 4]) subject to x_0 <= 4.
    private fun boxedRealModel() = exactModel(
        listOf(exactColumn(0L, 4L, integral = false), exactColumn(0L, integral = false)),
        matrix = listOf(exactEntries(1L)), rhs = longArrayOf(4L), costs = longArrayOf(-1L, 0L),
    )

    private fun BnbNodeLpDriver.assertOptimum(expected: Double, node: BnbNode, warm: Basis?): FloatLpResult {
        assertEquals(true, syncTo(node))
        val solved = requireNotNull(solveCurrentFloat(node, warm, ExecutionControl.Never).second)
        assertEquals(expected, solved.objective, 1e-6)
        return solved
    }

    // A child of `parent` that bounds column 0 by `localRow`; every child gives that row the same caller id.
    private fun childNode(
        id: Long,
        parent: BnbNode,
        warm: FloatLpResult,
        localRow: ExactLpNumber,
        boundChanges: List<BnbBoundChange> = emptyList(),
    ) = BnbNode(
        id = id, parent = parent, depth = 1, boundChanges = boundChanges,
        localRows = listOf(BnbLocalRow(upperRow(id = 100L, column = 0, rhs = localRow))),
        dualBound = -4.0, exactDualBound = null, warmBasis = warm.basis,
        branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
        parentLpObjective = -4.0, estimate = -4.0,
    )

    private fun upperRow(id: Long, column: Int, rhs: ExactLpNumber) = LpScopedRow(
        id = id,
        terms = ExactLpRowTerms.fromColumns(intArrayOf(column)) { ExactLpNumber.of(1L) },
        rhs = rhs,
        logical = exactColumn(0L, integral = false),
        metadata = ExactLpRow(global = false),
    )
}
