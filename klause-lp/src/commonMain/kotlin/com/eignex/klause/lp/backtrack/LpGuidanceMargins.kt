package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi

// Every float margin owned by backtracking's LP guidance, in one place so that each can be read against the
// others and against the LP engine's tolerances. Integrality checks use `lpIntegralityTolerance` from
// `lp.engine` directly.

// Below this a variable is effectively LP-integral or cost-free, so the configured selector decides
// (fixed-node MIP A/B over 1e-11..1e-6, 3 seeds, tied verdicts, objectives and nodes).
@InternalKlauseApi
const val LP_BRANCH_MIN_SCORE: Double = 1e-9
