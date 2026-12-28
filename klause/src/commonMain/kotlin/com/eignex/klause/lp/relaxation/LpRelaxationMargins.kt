package com.eignex.klause.lp.relaxation

import com.eignex.klause.lp.engine.MIN_SIMPLEX_TOLERANCE
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE

// Every float margin of LP relaxation, in one place so that each can be read against the others and against the
// tolerances of the LP engine they follow.

// Tighter simplex feasibility tolerance when re-solving a numerical leaf LP whose first float optimum was refused or
// only passed via scaled-row slack (for example, when a fixed big-M column widened a row's scaling or boundary drift
// pushed a residual past the declared tolerance): 1/100 of the solve's tolerance, floored at `MIN_SIMPLEX_TOLERANCE`
// (1e-9), keeps the retried primal point two orders of magnitude inside the source tolerance while staying above
// binary64 basis drift.
internal fun leafRetryFeasibilityTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    (0.01 * feasibilityTolerance).coerceIn(MIN_SIMPLEX_TOLERANCE, feasibilityTolerance)
