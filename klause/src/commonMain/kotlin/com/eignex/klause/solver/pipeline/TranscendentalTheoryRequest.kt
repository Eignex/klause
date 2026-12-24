package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan

/** Original exact real function source shared by traversal and heuristic neighborhood execution. */
class TranscendentalTheoryRequest internal constructor(
    /** Immutable source declarations, formula and exact function semantics. */
    val problem: TranscendentalProblem,
    /** Captured native-factor ownership and operation admission. */
    val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
)

/** Select source-bound transcendental completion without materializing continuous finite domains. */
fun TranscendentalProblem.pipelineRequest(): TranscendentalTheoryRequest = TranscendentalTheoryRequest(this)
