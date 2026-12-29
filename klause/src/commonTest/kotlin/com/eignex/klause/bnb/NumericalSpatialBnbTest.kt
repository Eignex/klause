package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.executionScope
import kotlin.math.abs
import kotlin.math.cos
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NumericalSpatialBnbTest {
    @Test
    fun `parallel spatial search stops when the budget permits only the root`() {
        val budget = NodeBudget(1)
        val result = solveCosine(budget)
        assertEquals(TerminationReason.BudgetExhausted, assertIs<BnbTerminal.Stopped>(result).reason)
        assertTrue(budget.exhausted())
    }

    @Test
    fun `parallel spatial search certifies the cosine minimum across a split`() {
        val budget = NodeBudget(64)
        val result = solveCosine(budget)
        assertEquals(-1.0, assertIs<BnbTerminal.Optimal>(result).objective, 2e-3)
        assertTrue(!budget.exhausted())
    }

    private fun solveCosine(budget: NodeBudget): BnbTerminal? {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 4.0),
                SpatialColumnSpec("y", BnbColumnKind.REAL, -1.0, 1.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Cos, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val build = SpatialBnbGraphBuild(graph, 0, 0, 0, 0, 0, 2)
        val checker = SpatialWitnessChecker { point, _, _ ->
            val sample = requireNotNull(build.toSample(point, 1e-6))
            val (x, y) = point
            if (x !in 0.0..4.0 || abs(y - cos(x)) > 1e-6) SpatialWitnessOutcome.Rejected
            else SpatialWitnessOutcome.Accepted(y, null, sample)
        }
        return executionScope(3) { scope ->
            NumericalSpatialBnbSearch(
                build, null, BacktrackParams(nodeBudget = budget), SolveStatsSink("spatial"),
                SpatialBnbConfig(optimalityTolerance = OptimalityTolerance(SemanticRational.fromDouble(1e-3))),
                checker, null, null, ExecutionControl.Never, scope = scope,
            ).use { it.runToEnd() }
        }
    }
}
