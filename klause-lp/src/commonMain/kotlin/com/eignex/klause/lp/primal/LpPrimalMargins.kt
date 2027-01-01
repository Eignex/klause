package com.eignex.klause.lp.primal

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance

// Float margins for shared LP primal heuristics (rounding, diving, feasibility pump, and RINS).

// Agreement tolerance between an incumbent coordinate and the current LP relaxation coordinate when
// selecting variables to fix in a RINS subproblem: follows the LP engine's integrality tolerance.
@InternalKlauseApi
fun rinsAgreementTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    lpIntegralityTolerance(feasibilityTolerance)
