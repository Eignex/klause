package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.lpIntegralityTolerance

// Every float margin of LP bounding, in one place so that each can be read against the others and against the
// tolerances of the LP point they are applied to.

// Slack before rounding an LP bound to an integer in implied-equality and no-bake OBBT passes: follows the shared
// LP integrality tolerance so widening only drops removals.
@InternalKlauseApi
fun equalityPinTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    lpIntegralityTolerance(feasibilityTolerance)
