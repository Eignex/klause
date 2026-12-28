package com.eignex.klause.backtrack

import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BacktrackTuningTest {
    @Test
    fun `work funded clause primal should solve with tuned initial work and yield to traversal`() {
        val pairs = 6
        val problem = Problem(
            numBoolVars = 2 * pairs,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = Array(pairs) { index ->
                Clause(intArrayOf(Lit.make(2 * index, true), Lit.make(2 * index + 1, true)))
            },
        ).bake()
        val objective = LinearObjective(boolWeights = LongArray(2 * pairs) { if (it % 2 == 0) 1L else 0L })
        val deferred = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(clausePrimalInitialWork = 0L, clausePrimalWorkDivisor = 2L),
        )
        val result = deferred.minimize(
            objective,
            BacktrackParams(randomSeed = 0L, lubyRestartBase = 2L),
        )
        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(0.0, optimal.objectiveValue)

        val bounded = BacktrackSolver(problem).withTuning(
            BacktrackTuning.DEFAULT.copy(clausePrimalInitialWork = 1L, clausePrimalWorkDivisor = 4L),
        )
        bounded.resumable(objective, BacktrackParams(randomSeed = 0L)).use { search ->
            var terminal: MinimizeResult? = null
            var sawReseedable = false
            var slices = 0
            while (terminal == null && slices < 100) {
                terminal = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 4L) { }
                if ((search as? ReseedGuard)?.canReseed == true) sawReseedable = true
                slices++
            }
            assertTrue(sawReseedable)
            assertEquals(0.0, assertIs<MinimizeResult.Optimal>(terminal).objectiveValue)
        }
    }

    @Test
    fun `source execution should accept backtrack tuning overrides and solve identically`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 3L))
        val options = ExecutionOptions(ExecutionOption.seed(0L)).withTuning(
            listOf(
                "backtrack.learned-reduction-interval=400",
                "backtrack.root-literal-limit=4096",
                "backtrack.lp-verify-work-divisor=50",
                "backtrack.lp-guidance-max-candidates=2048",
                "backtrack.pump-rounds=10",
            ),
        )
        for (engine in listOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED)) {
            val invocation = SourceSetup.prepare(
                SourceSetupRequest(
                    SourceAttachment(problem),
                    ExecutionOperation.OPTIMIZE,
                    engine,
                    objective,
                ),
            )
            val result = SourceSetup.execute(SourceExecutionRequest(invocation, options))
            val answer = assertIs<SourceAnswer.Optimal>(result.answer)
            val rational = assertIs<SourceValue.Rational>(answer.value)
            assertEquals(BigFraction.ofLong(10L), rational.value)
        }
    }
}
