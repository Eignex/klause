package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext

@InternalKlauseApi
fun LpSolveContext.Companion.forProblem(
    problem: Problem,
    numerical: Boolean = problem.semantics.relaxesFeasibility,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): LpSolveContext = finite(
    numerical = numerical,
    feasibilityTolerance = problem.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance(),
    tuning = tuning,
)
