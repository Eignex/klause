package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuild
import com.eignex.klause.bnb.SpatialColumnSpec
import com.eignex.klause.bnb.SpatialExpressionGraph
import com.eignex.klause.bnb.SpatialLinearRow
import com.eignex.klause.bnb.SpatialObjective
import com.eignex.klause.bnb.SpatialOpNode
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class NumericalSpatialNeighborhoodTest {
    private val build = run {
        val n = 6
        val columns = (0 until n).map { SpatialColumnSpec("x$it", BnbColumnKind.REAL, 0.0, 2.0) }.toMutableList()
        val ops = ArrayList<SpatialOpNode>()
        val coeffs = MutableList(n) { -0.25 }
        for (i in 0 until n) {
            for (j in i + 1 until n) {
                ops += SpatialOpNode(ops.size, NonlinearOperator.Product, intArrayOf(i, j), columns.size)
                columns += SpatialColumnSpec("w_${i}_$j", BnbColumnKind.REAL, 0.0, 4.0)
                coeffs += if ((i + j) % 2 == 0) -1.0 else 1.0
            }
        }
        val rows = listOf(
            SpatialLinearRow(IntArray(n) { it }, DoubleArray(n) { 1.0 }, lower = n * 0.5, upper = n * 1.5),
            SpatialLinearRow(
                IntArray(n) { it },
                DoubleArray(n) { if (it % 2 == 0) 1.0 else -1.0 },
                lower = -1.0,
                upper = 1.0,
            ),
        )
        SpatialBnbGraphBuild(
            SpatialExpressionGraph(columns, rows, ops, SpatialObjective(coeffs.toDoubleArray())),
            0, 0, 0, 0, 0, n,
        )
    }
    private val center = requireNotNull(build.toSample(DoubleArray(build.graph.columns.size) { 1.0 }, 1e-6))

    @Test
    fun `spatial alns repair should respect the tighter of the shared and subproblem budgets`() {
        for ((limit, subproblem, seed) in listOf(Triple(24L, 64L, 1L), Triple(200L, 16L, 2L))) {
            val budget = NodeBudget(limit)
            val tuning = BnbTuning(bnbLpWorkPerNode = 200L, spatialAlnsSubproblemNodes = subproblem)
            val neighborhood = NumericalSpatialNeighborhood(
                build, null, BacktrackParams(randomSeed = 7L), SpatialBnbConfig(tuning = tuning), budget,
                ExecutionControl.Never,
                { SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected } },
                { center to 0.0 }, { center }, { 0.0 }, { null },
            )
            val rounds = if (limit < subproblem) 100L else 1L
            neighborhood.open(seed, rounds, Long.MAX_VALUE, false).use { alns ->
                assertTrue(alns.advance(ExecutionControl.Never, Long.MAX_VALUE))
            }
            assertTrue(budget.spent > 0L)
            assertEquals(limit < subproblem, budget.exhausted(), "limit=$limit subproblem=$subproblem")
        }
    }

    @Test
    fun `spatial alns repair should pause across small instruction slices and resume to completion`() {
        val budget = NodeBudget(160)
        val config = SpatialBnbConfig(tuning = BnbTuning(bnbLpWorkPerNode = 200L, spatialAlnsSubproblemNodes = 36L))
        val neighborhood = NumericalSpatialNeighborhood(
            build, null, BacktrackParams(randomSeed = 7L), config, budget, ExecutionControl.Never,
            { SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected } },
            { center to 0.0 }, { center }, { 0.0 }, { null },
        )

        neighborhood.open(3L, 1L, Long.MAX_VALUE, false).use { alns ->
            val firstDone = alns.advance(ExecutionControl.Never, 8L)
            val spentAfterFirst = budget.spent
            assertFalse(firstDone, "expected first small slice to pause instead of finishing")
            var slices = 1
            var done = false
            while (!done && slices < 30) {
                done = alns.advance(ExecutionControl.Never, 8L)
                slices++
            }
            assertTrue(done, "expected resumed subproblem to finish within 30 small slices")
            assertTrue(budget.spent >= spentAfterFirst)
            assertFalse(budget.exhausted())
        }
    }
}
