package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.solver.validation.workingFeasibilityTolerance

// Translates a source's effective feasibility policy into the float simplex's primal feasibility tolerance.
// Exact solves use the default float simplex tolerance for guidance and certify every claim in exact arithmetic.
@InternalKlauseApi
fun SourceTolerance?.simplexFeasibilityTolerance(): Double = workingFeasibilityTolerance()

@InternalKlauseApi
fun LpFloatSolveContext.Companion.forProblem(
    problem: Problem,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): LpFloatSolveContext = numerical(
    feasibilityTolerance = problem.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance(),
    tuning = tuning,
)
