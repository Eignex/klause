package com.eignex.klause.propagation

internal fun PropagationState.sweepRetiredGeneralMetadata(budget: ReclamationPreparation) {
    if (nativeEngine != null) return
    val rows = learned.initializedStore ?: return
    if (rows.hasEmptyReservation) {
        budget.fund(12L, 16L)
        rows.releaseEmptyReservation()
        budget.advanced()
    }
    while (rows.hasRetiredRows) {
        budget.fund(32L, 16L)
        learned.releaseRetiredMetadata()
        budget.advanced()
    }
    rows.sweepDirectory(budget)
}
