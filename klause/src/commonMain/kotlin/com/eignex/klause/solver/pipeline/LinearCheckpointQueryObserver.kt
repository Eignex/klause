package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.solver.evidence.SourceCondition

internal interface LinearCheckpointQueryObserver {
    fun begin(condition: SourceCondition, continued: Boolean, budget: SourceLpBudget)
    fun end(result: LinearAuthorityResult, budget: SourceLpBudget)
}
