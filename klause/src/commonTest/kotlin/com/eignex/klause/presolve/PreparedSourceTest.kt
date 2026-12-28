package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solver.pipeline.linear.prepareOpenSource
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContains
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PreparedSourceTest {
    @Test
    fun `required source encoders should report cost under a spent elective allowance`() {
        val budget = PresolveBudget(0L)
        val problem = realProblem(
            Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), LinearOp.LE, BigFraction.ONE),
        )

        problem.prepareOpenSource(config = PresolveConfig.NONE, budget = budget)

        val stage = budget.preparationStages.single { it.stage == PresolvePreparationStage.SOURCE_ROWS }
        assertEquals(PresolveInvocationOutcome.COMPLETE, stage.outcome)
        assertTrue(stage.nativeWork > 0L)
        assertEquals(0L, budget.spent())
        assertTrue(budget.invocations.isEmpty())
    }

    private fun aggregatable(): Problem = intProblem(
        openBounds(3),
        Linear(longArrayOf(1, -1, -2), intArrayOf(0, 1, 2), LinearOp.EQ, 0L),
        Linear(longArrayOf(1, 2), intArrayOf(1, 2), LinearOp.LE, 4L),
    )

    @Test
    fun `preparation should report the passes that rewrote the model`() {
        val prepared = PresolvePipeline.prepareSource(aggregatable())

        assertTrue(prepared.changed)
        assertContains(prepared.stats.passes, PresolvePass.AGGREGATE_SUB_SUMS.id)
    }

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

        assertContains(prepared.stats.passes, PresolvePass.AGGREGATE_SUB_SUMS.id)
        assertTrue(parent.remaining() > 0L)
    }

    @Test
    fun `a model that already passed the phase should not be prepared again`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 9) },
            Linear(longArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0L),
            Linear(longArrayOf(1, 1), intArrayOf(1, 2), LinearOp.LE, 4L),
        ).bake()

        val prepared = PresolvePipeline.prepareSource(problem)

        assertSame(problem, prepared.problem)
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
