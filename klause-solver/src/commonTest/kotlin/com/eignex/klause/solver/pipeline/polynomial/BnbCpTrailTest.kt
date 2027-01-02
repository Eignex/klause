package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.NumericalSpatialBnbAdapter
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialColumnSpec
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.SpatialObjective
import com.eignex.klause.bnb.SpatialOpNode
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.rootNode
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactEntries
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.atomIdOf
import com.eignex.klause.propagation.bake
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class BnbCpTrailTest {
    private val rejecting = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected }

    private fun child(
        id: Long,
        parent: BnbNode,
        bound: Double,
        col: Int,
        upper: Boolean,
        changes: List<BnbBoundChange>,
    ) = BnbNode(
        id, parent, parent.depth + 1, changes, emptyList(), bound, null, null, col, upper, 0.5, bound, bound,
    )

    @Test
    fun `interrupted branch replay retracts partial pins before resuming the same child`() {
        val session = PropagationSession(intProblem(arrayOf(IntDomain(0, 10))).bake(), ExecutionControl.Never)
        val child = child(
            2L, rootNode(), -10.0, 0, true,
            listOf(BnbBoundChange(0, false, 3L), BnbBoundChange(0, true, 6L)),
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
        val session = PropagationSession(intProblem(arrayOf(IntDomain(0, 10))).bake(), ExecutionControl.Never)
        val trail = BnbCpTrail(session, rootLevel = 0) { step ->
            step.boundChanges.all { session.pinIntBound(it.column, it) }
        }
        val model = exactModel(
            listOf(exactColumn(0L, 10L), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(1L)), rhs = longArrayOf(10L), costs = longArrayOf(-1L, 0L),
        )
        val root = rootNode(id = 0L)
        val left = child(1L, root, -10.0, 0, true, listOf(BnbBoundChange(0, true, 6L)))
        val leftChild = child(2L, left, -6.0, 0, true, listOf(BnbBoundChange(0, true, 3L)))
        val right = child(3L, root, -10.0, 0, false, listOf(BnbBoundChange(0, false, 7L)))
        BnbNodeLpDriver(LpScopedSolver(LpExactState(model), context = LpSolveContext.finite(true))).use { driver ->
            fun assertStep(node: BnbNode, expectedOpt: Double, min: Long, max: Long, shared: Int? = null) {
                assertEquals(true, trail.syncTo(node, ExecutionControl.Never))
                assertEquals(min, session.intDomain(0).min)
                assertEquals(max, session.intDomain(0).max)
                assertEquals(true, driver.syncTo(node))
                val solved = requireNotNull(driver.solveCurrentFloat(node, null, ExecutionControl.Never).second)
                assertEquals(expectedOpt, solved.objective, 1e-6)
                shared?.let { assertEquals(it, driver.lastSharedNodes) }
            }
            assertStep(root, -10.0, 0L, 10L)
            assertStep(left, -6.0, 0L, 6L, shared = 1)
            assertStep(leftChild, -3.0, 0L, 3L, shared = 2)
            assertStep(right, -10.0, 7L, 10L, shared = 1)
            assertStep(root, -10.0, 0L, 10L, shared = 1)
        }
    }

    @Test
    fun `syncToNode retains FBBT discrete pins on PropagationSession for child nodes`() {
        val session = PropagationSession(
            intProblem(arrayOf(IntDomain(0, 10), IntDomain(0, 10))).bake(), ExecutionControl.Never,
        )
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("x0", BnbColumnKind.INTEGER, 0.0, 10.0, intVarId = 0),
                SpatialColumnSpec("x1", BnbColumnKind.INTEGER, 0.0, 10.0, intVarId = 1),
                SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 4.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2)),
            objective = null,
        )
        val root = rootNode(id = 0L)
        val child = child(1L, root, Double.NEGATIVE_INFINITY, 1, true, listOf(BnbBoundChange(1, true, 5L)))
        requireNotNull(
            NumericalSpatialBnbAdapter.open(
                graph, SpatialBnbConfig(feasibilityTolerance = 1e-6), rejecting,
                discreteTrail = BnbCpTrail(session, graph = graph),
            ),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            assertEquals(2L, session.intDomain(0).max)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            assertEquals(2L, session.intDomain(0).max)
        }
    }

    @Test
    fun `search interrupted while pinning integer bounds should stop without a verdict`() {
        var interrupted: () -> Boolean = { false }
        val stop = ExecutionControl { interrupted() }
        val session = PropagationSession(intColumns(IntDomain(0, 255), IntDomain(0, 255)), stop)
        val state = session.explanationState
        val thresholds = IntArray(128) { state.atomVarGe(0, it.toLong() + 1) }
        interrupted = { state.atoms.truth[state.atomIdOf(thresholds[15])] == 1 }
        val graph = SpatialExpressionGraph(
            columns = List(2) { SpatialColumnSpec("x$it", BnbColumnKind.INTEGER, 0.0, 255.0, intVarId = it) },
            linearRows = List(2) { SpatialLinearRow(intArrayOf(it), doubleArrayOf(1.0), lower = 129.0) },
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0)),
        )
        val adapter = requireNotNull(
            NumericalSpatialBnbAdapter.open(
                graph, SpatialBnbConfig(), rejecting, discreteTrail = BnbCpTrail(session, graph = graph),
            ),
        )
        assertIs<BnbTerminal.Stopped>(adapter.use { BnbEngine(it, BnbConfig().withLpTolerances()).run(stop) })
    }
}
