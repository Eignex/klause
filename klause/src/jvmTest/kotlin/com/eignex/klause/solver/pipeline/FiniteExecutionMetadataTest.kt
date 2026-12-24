package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.finite.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

@RunWith(Parameterized::class)
class FiniteExecutionMetadataTest(
    private val engine: FiniteEngine,
    private val options: ExecutionOptions,
    private val expected: Boolean,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{index} {0}")
        fun configurations(): List<Array<Any>> = listOf(
            arrayOf(FiniteEngine.FIXED, ExecutionOptions(), true),
            arrayOf(FiniteEngine.BACKTRACK, ExecutionOptions(), true),
            arrayOf(FiniteEngine.LOCAL_SEARCH, ExecutionOptions(), false),
            arrayOf(FiniteEngine.ALNS, ExecutionOptions(), false),
            arrayOf(FiniteEngine.MIXED, ExecutionOptions(
                ExecutionOption.backtrackArms(1), ExecutionOption.localSearchArms(1),
            ), true),
            arrayOf(FiniteEngine.MIXED, ExecutionOptions(
                ExecutionOption.backtrackArms(0), ExecutionOption.localSearchArms(1),
            ), false),
        )
    }

    @Test
    fun `finite satisfaction metadata should follow the selected worker mix`() {
        assertAdmission(Problem(1, 0, emptyArray(), emptyArray()), objective = null)
    }

    @Test
    fun `finite optimization metadata should follow the selected worker mix`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())

        assertAdmission(problem, LinearObjective(intCoefficients = longArrayOf(1)))
    }

    private fun assertAdmission(problem: Problem, objective: LinearObjective?) {
        val request = plainRequest(problem, objective, engine, options, NodeBudget(4), arms = 1)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(expected, result.completeSearchAdmitted)
    }
}
