package com.eignex.klause.lp.relaxation

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.util.numbers.BigFraction

// Translates a source's effective feasibility policy into the float simplex's primal feasibility tolerance.
// Exact solves use the default float simplex tolerance for guidance and certify every claim in exact arithmetic.
internal fun SourceTolerance?.simplexFeasibilityTolerance(): Double {
    val policy = this ?: return SIMPLEX_FEASIBILITY_TOLERANCE
    if (policy.isExact) return SIMPLEX_FEASIBILITY_TOLERANCE
    val abs = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator).toDouble()
    val rel = BigFraction.of(policy.relative.numerator, policy.relative.denominator).toDouble()
    val raw = if (abs > 0.0) abs else rel
    return simplexToleranceFor(raw)
}

internal fun LpSolveContext.Companion.forProblem(
    problem: Problem,
    numerical: Boolean = problem.semantics.relaxesFeasibility,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): LpSolveContext = finite(
    numerical = numerical,
    feasibilityTolerance = problem.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance(),
    tuning = tuning,
)
