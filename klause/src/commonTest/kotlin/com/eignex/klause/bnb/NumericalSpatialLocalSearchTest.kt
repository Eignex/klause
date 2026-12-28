package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NumericalSpatialLocalSearchTest {

    @Test
    fun `a stalled probe yields only to a checked leader and ties preserve ownership`() {
        val leader = SpatialProbeLeader()
        leader.checked(2, Double.NaN)
        assertFalse(leader.shouldYield(1))
        leader.checked(1, 4.0)
        leader.checked(2, 4.0)
        assertTrue(leader.shouldYield(2))
        assertFalse(leader.shouldYield(1))
        leader.checked(2, 3.0)
        assertFalse(leader.shouldYield(2))
        assertTrue(leader.shouldYield(1))
    }

    @Test
    fun `numerical spatial local search should optimize binary quadratic objective with unfolded epigraph`() {
        val budget = NodeBudget(60)
        val search = binarySearch(budget)
        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(-3.0, best.objective, 1e-6)
        assertTrue(best.sample.boolValue(0))
        assertTrue(!best.sample.boolValue(1))
        assertTrue(budget.spent > 0L)
    }

    @Test
    fun `a trailing probe leaves a verified incumbent and frees its lane before the move limit`() {
        val leader = SpatialProbeLeader()
        leader.checked(1, -3.0)
        val search = binarySearch(null, leader)
        val result = search.use { it.runInstructionSlice(ExecutionControl.Never, Long.MAX_VALUE, 60L) {} }
        val best = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(-3.0, best.objective, 1e-6)
        assertTrue(search.chargedInstructions in 1L until 60L)
    }

    private fun binarySearch(budget: NodeBudget?, leader: SpatialProbeLeader? = null): NumericalSpatialLocalSearch {
        // min obj s.t. obj = -3*x0 - 2*x1 + 10*(x0*x1), x0, x1 in {0, 1}.
        // Optimum: x0 = 1, x1 = 0 -> obj = -3.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.BOOLEAN, 0.0, 1.0, boolVarId = 0),
            SpatialColumnSpec("x1", BnbColumnKind.BOOLEAN, 0.0, 1.0, boolVarId = 1),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 1.0),
            SpatialColumnSpec("obj", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val rows = listOf(
            SpatialLinearRow(
                intArrayOf(0, 1, 2, 3),
                doubleArrayOf(-3.0, -2.0, 10.0, -1.0),
                lower = 0.0,
                upper = 0.0,
            ),
        )
        val ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false))
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0)),
        )
        val build = SpatialBnbGraphBuild(
            graph = graph,
            boolOffset = 0,
            intOffset = 2,
            realOffset = 2,
            sourceBoolCount = 2,
            sourceIntCount = 0,
            sourceRealCount = 2,
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x0 = if (pt[0] >= 0.5) 1.0 else 0.0
            val x1 = if (pt[1] >= 0.5) 1.0 else 0.0
            val obj = -3.0 * x0 - 2.0 * x1 + 10.0 * x0 * x1
            val sample = Sample(booleanArrayOf(x0 >= 0.5, x1 >= 0.5), LongArray(0), doubleArrayOf(x0 * x1, obj))
            SpatialWitnessOutcome.Accepted(obj, BigFraction.ofDouble(obj), sample)
        }
        return NumericalSpatialLocalSearch(
            build = build,
            config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6),
            witnessChecker = checker,
            nodeBudget = budget,
            seed = 7L,
            probeLeader = leader,
            externalCutoff = { if (leader != null) -3.0 else Double.POSITIVE_INFINITY },
        )
    }

    @Test
    fun `numerical spatial local search should polish continuous coordinates on mixed nonlinear problem`() {
        // min w + b s.t. w = x^2, x in [1, 2], b in {0, 1}, x + b >= 1.5.
        // Optimum: x = 1, b = 1 -> 2.0.
        val cols = listOf(
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0, boolVarId = 0),
            SpatialColumnSpec("x", BnbColumnKind.REAL, 1.0, 2.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 4.0),
        )
        val rows = listOf(SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 1.5))
        val ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(1), 2, readsSlack = false))
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(1.0, 0.0, 1.0)),
        )
        val build = SpatialBnbGraphBuild(
            graph = graph,
            boolOffset = 0,
            intOffset = 1,
            realOffset = 1,
            sourceBoolCount = 1,
            sourceIntCount = 0,
            sourceRealCount = 2,
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val b = if (pt[0] >= 0.5) 1.0 else 0.0
            val x = pt[1]
            val w = pt[2]
            if (x in 1.0 - 1e-6..2.0 + 1e-6 && x + b >= 1.5 - 1e-6 && abs(w - x * x) <= 1e-5) {
                val obj = x * x + b
                val sample = Sample(booleanArrayOf(b >= 0.5), LongArray(0), doubleArrayOf(x, w))
                SpatialWitnessOutcome.Accepted(obj, BigFraction.ofDouble(obj), sample)
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val search = NumericalSpatialLocalSearch(
            build = build,
            config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6),
            witnessChecker = checker,
            nodeBudget = NodeBudget(80),
            seed = 11L,
        )
        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} }

        val best = assertIs<MinimizeResult.BestFound>(result)
        assertTrue(best.objective <= 2.25 + 1e-4)
    }

    @Test
    fun `numerical spatial local search should return sat on feasible satisfaction graph`() {
        // Find x in [0, 3], y in [0, 3] with x * y = 4.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 3.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 3.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 4.0, 4.0),
        )
        val ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false))
        val graph = SpatialExpressionGraph(columns = cols, linearRows = emptyList(), ops = ops, objective = null)
        val build = SpatialBnbGraphBuild(
            graph = graph,
            boolOffset = 0,
            intOffset = 0,
            realOffset = 0,
            sourceBoolCount = 0,
            sourceIntCount = 0,
            sourceRealCount = 3,
        )
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x = pt[0]
            val y = pt[1]
            if (x in -1e-6..3.0 + 1e-6 && y in -1e-6..3.0 + 1e-6 && abs(x * y - 4.0) <= 1e-5) {
                SpatialWitnessOutcome.Accepted(
                    0.0,
                    BigFraction.ZERO,
                    Sample(BooleanArray(0), LongArray(0), pt.copyOf()),
                )
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val search = NumericalSpatialLocalSearch(
            build = build,
            config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, satisfactionOnly = true),
            witnessChecker = checker,
            nodeBudget = NodeBudget(80),
            seed = 3L,
        )
        val result = search.use { it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) }

        val sat = assertIs<SolveResult.Sat>(result)
        assertEquals(4.0, sat.assignment.approximateRealValue(0) * sat.assignment.approximateRealValue(1), 1e-4)
    }
}
