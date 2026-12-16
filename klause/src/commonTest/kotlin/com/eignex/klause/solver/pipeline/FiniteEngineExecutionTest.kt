package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FiniteEngineExecutionTest {
    @Test
    fun `disabling row admission should keep the automatic integer learning workers`() {
        val automatic = integerLearningSessions(emptyList())

        val declined = integerLearningSessions(listOf("integer-row-admission=false"))

        assertTrue(automatic > 0L)
        assertEquals(automatic, declined)
    }

    @Test
    fun `disabling row reuse should keep the automatic integer learning workers`() {
        val automatic = integerLearningSessions(emptyList())

        val withoutReuse = integerLearningSessions(listOf("integer-row-reuse=false"))

        assertTrue(automatic > 0L)
        assertEquals(automatic, withoutReuse)
    }

    private fun integerLearningSessions(settings: List<String>): Long {
        val model = Problem.of(0, 4, Array(4) { IntDomain(0, 3) }, arrayOf(
            Linear(intArrayOf(-3, -5, -7, -4), intArrayOf(0, 1, 2, 3), LinearOp.LE, -17),
        ))
        val shape = FiniteSolveShape(model, true, false, null,
            LinearObjective(intCoefficients = longArrayOf(4, 6, 9, 5)), 0, null)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE,
            executionOptions = ExecutionOptions.parse(settings), nodeBudget = NodeBudget(64),
        )

        val outcome = assertIs<FiniteSolveOutcome.Completed>(
            FinitePipeline.solve(request, FiniteSolveCallbacks({}, {})).outcome)
        return outcome.stats.search.learning["learningIntegerSessions"] ?: 0L
    }
}
