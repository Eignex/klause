package com.eignex.klause.presolve
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.openBounds
import com.eignex.klause.solver.presolve.PresolvePipeline
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class PreparedSourceTest {
    private fun aggregatable(): Problem = intProblem(
        openBounds(3),
        Linear(longArrayOf(1, -1, -2), intArrayOf(0, 1, 2), LinearOp.EQ, 0L),
        Linear(longArrayOf(1, 2), intArrayOf(1, 2), LinearOp.LE, 4L),
    )

    @Test
    fun `source reduction should run after routing slice exhaustion`() {
        val parent = PresolveBudget(20_000L)
        val routeStop = parent.slice(parent.remaining() / 2)
        routeStop.charge(10_000L)
        assertTrue(routeStop())

        val prepared = PresolvePipeline.prepareSource(
            aggregatable(),
            cancellation = parent.orSpent(ExecutionControl.Never),
            presolveBudget = parent,
        )

        assertTrue(prepared.changed)
        assertTrue(parent.remaining() > 0L)
    }

    @Test
    fun `the bounded lane should presolve the prepared model rather than the caller model`() {
        val prepared = PreparedSource(
            source = aggregatable(),
            problem = intProblem(
                IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(3, 3), null, null),
                Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 4L),
            ),
            infeasible = false,
            objective = null,
            passesFired = emptyList(),
            rebuild = SourceRebuilds.NONE,
            budget = null,
        )

        val outcome = PresolvePipeline.run(prepared, null, PresolveConfig.DEFAULT, solutionSetSensitive = false)

        assertEquals(2, outcome.problem.numIntVars)
    }
}
