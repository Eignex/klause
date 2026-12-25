package com.eignex.klause.presolve

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class PresolveTuningTest {
    @Test
    fun `presolve config should apply tuning overrides and keep them across derived copies`() {
        val tuning = PresolveTuning.DEFAULT.copy(
            maxPresolveRounds = 6,
            cappedProbeBudgetPerVar = 12,
            cappedProbeTotalBudget = 300,
        )
        val tuned = PresolveConfig.DEFAULT.withTuning(tuning)

        assertEquals(6, tuned.maxRounds)
        assertEquals(12, tuned.probeBudgetPerVar())
        assertEquals(300, tuned.probeTotalBudget())
        val effort = tuned.withEffort(abortFraction = 0.01)
        assertEquals(6, effort.maxRounds)
        assertEquals(12, effort.probeBudgetPerVar())
        assertEquals(300, effort.probeTotalBudget())
        val localSearch = tuned.forLocalSearch()
        assertEquals(6, localSearch.maxRounds)
        assertEquals(12, localSearch.probeBudgetPerVar())
        assertEquals(300, localSearch.probeTotalBudget())
    }

    @Test
    fun `explicit max rounds on presolve config should take precedence over tuning default`() {
        val defaultRounds = PresolveTuning.DEFAULT.maxPresolveRounds
        val explicitCtor = PresolveConfig(maxRounds = defaultRounds)
            .withTuning(PresolveTuning.DEFAULT.copy(maxPresolveRounds = 6))
        val explicitEffort = PresolveConfig.DEFAULT.withEffort(maxRounds = defaultRounds)
            .withTuning(PresolveTuning.DEFAULT.copy(maxPresolveRounds = 6))
        val unspecifiedEffort = PresolveConfig.DEFAULT.withEffort(abortFraction = 0.01)
            .withTuning(PresolveTuning.DEFAULT.copy(maxPresolveRounds = 6))

        assertEquals(defaultRounds, explicitCtor.maxRounds)
        assertEquals(defaultRounds, explicitEffort.maxRounds)
        assertEquals(6, unspecifiedEffort.maxRounds)
    }

    @Test
    fun `presolver should honor overridden max presolve rounds from tuning`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 8),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0),
        ).bake()
        val zeroRounds = PresolveConfig.DEFAULT.withTuning(PresolveTuning.DEFAULT.copy(maxPresolveRounds = 0))
        val skipped = Presolver.run(problem, zeroRounds)
        val normal = Presolver.run(problem, PresolveConfig.DEFAULT)

        assertTrue(skipped.problem.rootIntDomains().none { it == IntDomain(4, 4) })
        assertTrue(normal.problem.rootIntDomains().any { it == IntDomain(4, 4) })
        assertTrue(normal.problem.factors.size < skipped.problem.factors.size)
    }

    @Test
    fun `matrix row sweep should skip diophantine hole carving when span cap is zero`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 4), IntDomain(0, 2)),
            Linear(intArrayOf(1, -2), intArrayOf(0, 1), LinearOp.EQ, 0),
        ).bake()
        val noCarve = assertNotNull(
            PresolveMatrixCodec.loadFinite(
                problem,
                tuning = PresolveTuning.DEFAULT.copy(diophantineDomainSpanCap = 0L),
            ),
        )
        MatrixRowSweep.sweep(noCarve, noCarve.newCursor(), control = ExecutionControl.Never)

        val defaultCarve = assertNotNull(PresolveMatrixCodec.loadFinite(problem))
        MatrixRowSweep.sweep(defaultCarve, defaultCarve.newCursor(), control = ExecutionControl.Never)

        val noCarveDom = assertNotNull(noCarve.columns.closedIntDomainOrNull(0))
        val defaultDom = assertNotNull(defaultCarve.columns.closedIntDomainOrNull(0))
        assertTrue(1L in noCarveDom && 3L in noCarveDom)
        assertTrue(1L !in defaultDom && 3L !in defaultDom)
        assertTrue(0L in defaultDom && 2L in defaultDom && 4L in defaultDom)
    }

    @Test
    fun `source execution should accept presolve tuning overrides and solve identically`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 3L))
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )
        val options = ExecutionOptions().withTuning(
            listOf(
                "presolve.max-presolve-rounds=4",
                "presolve.rerun-change-fraction=0.05",
                "presolve.diophantine-domain-span-cap=16",
            ),
        )
        val request = SourceExecutionRequest(invocation, options)
        val result = SourceSetup.execute(request)
        val answer = assertIs<SourceAnswer.Optimal>(result.answer)
        val rational = assertIs<SourceValue.Rational>(answer.value)
        assertEquals(BigFraction.ofLong(10L), rational.value)
    }
}
