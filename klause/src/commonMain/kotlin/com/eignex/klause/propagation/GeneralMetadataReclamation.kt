package com.eignex.klause.propagation

internal fun PropagationState.sweepRetiredGeneralMetadata(budget: ReclamationPreparation) {
    if (nativeEngine != null) return
    learned.sweepRetiredRows(budget, rowWork = 32L)
}
