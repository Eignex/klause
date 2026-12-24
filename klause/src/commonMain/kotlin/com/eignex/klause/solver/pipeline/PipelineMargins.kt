package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE

// Every float margin of the solve pipeline, in one place so that each can be read against the others and against the
// tolerances of the LP engine underneath. Integrality checks in joint repair and nonlinear BnB use
// `lpIntegralityTolerance` from `lp.engine` directly.

// Relative slack between a local-search arm's claimed objective and the exact one when continuous terms weigh in:
// 10x the LP feasibility tolerance (matches `objectiveClaimTolerance` in witness validation).
internal fun openObjectiveTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance
