package com.eignex.klause.bnb

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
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
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class BnbTuningTest {
    @Test
    fun `source execution should accept bnb tuning overrides and solve identically`() {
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
                "bnb.polish-max-rounds=6",
                "bnb.aggressive-root-cut-rounds=2",
                "bnb.rounding-heuristic-cadence=4",
            ),
        )
        val request = SourceExecutionRequest(invocation, options)
        val result = SourceSetup.execute(request)
        val answer = assertIs<SourceAnswer.Optimal>(result.answer)
        val rational = assertIs<SourceValue.Rational>(answer.value)
        assertEquals(BigFraction.ofLong(10L), rational.value)
    }
}
