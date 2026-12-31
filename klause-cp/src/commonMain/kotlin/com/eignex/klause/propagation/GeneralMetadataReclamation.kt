package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation

internal fun PropagationState.sweepRetiredGeneralMetadata(budget: ReclamationPreparation) {
    if (nativeEngine != null) return
    learned.sweepRetiredRows(budget, rowWork = 32L)
}
