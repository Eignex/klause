package com.eignex.klause.solver.theory

import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan

// Original exact real function source shared by traversal and heuristic neighborhood execution.
internal class TranscendentalTheoryRequest(
    val problem: TranscendentalProblem,
    val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
)
