package com.eignex.klause.localsearch

/**
 * Drops candidates whose variable moved within the last [tenure] accepted moves (F. Glover, "Tabu Search—Part I",
 * ORSA Journal on Computing 1, 1989, https://doi.org/10.1287/ijoc.1.3.190). [aspiration] can still admit a tabu
 * move. When every candidate is tabu and none aspires, the filter passes all of them so the strategy never starves.
 */
data class TabuFilter(
    val tenure: Int = 10,
    val aspiration: AspirationCriterion = AspirationCriterion.AllowAllWhenAllTabu,
) {
    /** Shared [TabuFilter] helpers. */
    companion object {
        /** No tabu filtering at all — every raw candidate passes through. */
        val Disabled: TabuFilter = TabuFilter(tenure = 0)
    }
}

/** Per-move criterion that admits a tabu move despite the tenure check. */
sealed interface AspirationCriterion {
    /** No per-move admission — only the [TabuFilter] "everything tabu" fallback applies. */
    data object AllowAllWhenAllTabu : AspirationCriterion

    /** Admit a tabu move that lowers violations or improves a feasible objective without adding violations. */
    data object OrImproving : AspirationCriterion
}
