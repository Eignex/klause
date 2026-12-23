package com.eignex.klause.backtrack.lp

// Every float margin with which the backtracking search reads an LP point, in one place so that each can be
// read against the others and against the tolerances of the LP engine that produced the point.

// Below this a variable is effectively LP-integral or cost-free, so the configured selector decides.
internal const val LP_BRANCH_MIN_SCORE: Double = 1e-9

// An LP value this close to an integer is integral: to hints, to the passive variable choice, to the
// directional history and to the feasibility pump.
internal const val LP_INTEGRALITY_TOLERANCE: Double = 1e-6
