package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation

internal fun PropagationState.sweepRetiredGeneralIntegerRows(budget: ReclamationPreparation) {
    if (nativeEngine != null) return
    // The held objective cutoff row subscribes to the same index, so only without it does an empty cache drop it whole.
    if (learned.integerRows.isNullOrEmpty() && objectiveCutoffIndex < 0 && intEvents.overflow != null) {
        budget.fund(16L)
        intEvents.overflow = null
        budget.advanced()
    }
    if (learned.integerRows.isNullOrEmpty() && boolRowAdvisors != null) {
        budget.fund(16L)
        boolRowAdvisors = null
        budget.advanced()
    }
    learned.integerRows?.let { rows ->
        val scratch = rows.trimmingScratchBytes
        if (rows.trimmingWork > 0L && budget.supports(rows.trimmingWork, scratch)) {
            budget.fund(rows.trimmingWork, scratch)
            rows.trim()
            budget.advanced()
        }
    }
    boolRowAdvisors?.let { advisors ->
        if (learned.retiredCount > 0) advisors.sweep(learned.retiredCount, budget) { retiredLearnedFactor(it) }
        if (advisors.size == 0) {
            budget.fund(4L)
            boolRowAdvisors = null
            budget.advanced()
        }
    }
    val overflow = intEvents.overflow ?: return
    if (learned.retiredCount > 0) overflow.sweep(learned.retiredCount, budget) { retiredLearnedFactor(it) }
    if (overflow.size == 0) {
        budget.fund(4L)
        intEvents.overflow = null
        budget.advanced()
    }
}
