package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.executionScope
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NumericalSpatialBnbTest {
    @Test
    fun `parallel spatial search closes a fractional root with a checked integer optimum`() {
        val graph = SpatialExpressionGraph(
            columns = List(3) { SpatialColumnSpec("b$it", BnbColumnKind.BOOLEAN, 0.0, 1.0, boolVarId = it) },
            linearRows = listOf(SpatialLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), lower = 1.5)),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0, 1.0)),
        )
        val build = SpatialBnbGraphBuild(graph, 0, 3, 3, 3, 0, 0)
        val checker = SpatialWitnessChecker { point, _, _ ->
            val sample = requireNotNull(build.toSample(point, 1e-6))
            val cost = (0..2).count { sample.boolValue(it) }
            if (cost < 2) SpatialWitnessOutcome.Rejected
            else SpatialWitnessOutcome.Accepted(cost.toDouble(), null, sample)
        }

        val terminal = executionScope(3) { scope ->
            NumericalSpatialBnbSearch(
                build, null, BacktrackParams(nodeBudget = NodeBudget(32)), SolveStatsSink("spatial"),
                SpatialBnbConfig(discreteSource = true), checker, null, null, ExecutionControl.Never, scope = scope,
            ).use { it.runToEnd() }
        }

        assertEquals(2.0, assertIs<BnbTerminal.Optimal>(terminal).objective)
    }
}
