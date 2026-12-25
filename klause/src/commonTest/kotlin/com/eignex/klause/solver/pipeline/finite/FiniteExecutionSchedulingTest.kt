package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.FiniteSolveShape
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class FiniteExecutionSchedulingTest {
    @Test
    fun `finite optimization should run the source annotation worker`() {
        val problem = Problem.of(1, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val hints = SearchHints(listOf(SearchGroup(intArrayOf(0), intArrayOf(0))))
        val shape = FiniteSolveShape(problem, true, false,
            LinearObjective(longArrayOf(1), longArrayOf(1)), searchHints = hints)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.MIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = NodeBudget(8),
        )

        val completed = request.complete()

        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        assertTrue(completed.stats.portfolio.arms.any { it.label == "bt/annotation" })
    }
}
