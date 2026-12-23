package com.eignex.klause.localsearch

import com.eignex.klause.solution.Move

/**
 * Drops candidates whose variable moved within the last [tenure] accepted moves (F. Glover, "Tabu Search—Part I",
 * ORSA Journal on Computing 1, 1989, https://doi.org/10.1287/ijoc.1.3.190). [aspiration] can still admit a tabu
 * move. When every candidate is tabu and none aspires, the filter passes all of them so the strategy never starves.
 */
data class TabuFilter(
    val tenure: Int = 10,
    val aspiration: AspirationCriterion = AspirationCriterion.AllowAllWhenAllTabu,
) {
    /** Filter [raw], dropping tabu moves (subject to aspiration). */
    fun filter(state: LocalSearchState, raw: List<Move>): List<Move> {
        if (tenure <= 0 || raw.isEmpty()) return raw

        // Skips the allocation when nothing is tabu.
        var anyTabu = false
        for (m in raw) {
            if (state.tabu.isTaboo(m, tenure)) {
                anyTabu = true
                break
            }
        }
        if (!anyTabu) return raw

        val admitted = ArrayList<Move>(raw.size)
        for (m in raw) {
            val tabu = state.tabu.isTaboo(m, tenure)
            if (!tabu || aspiration.admitsTabu(state, m)) admitted.add(m)
        }
        return admitted.ifEmpty { raw }
    }

    /** Shared [TabuFilter] helpers. */
    companion object {
        /** No tabu filtering at all — every raw candidate passes through. */
        val Disabled: TabuFilter = TabuFilter(tenure = 0)
    }
}

/** Per-move criterion that admits a tabu move despite the tenure check. */
sealed interface AspirationCriterion {
    /** True iff the tabu [move] should be admitted anyway. */
    fun admitsTabu(state: LocalSearchState, move: Move): Boolean

    /** No per-move admission — only the [TabuFilter] "everything tabu" fallback applies. */
    data object AllowAllWhenAllTabu : AspirationCriterion {
        override fun admitsTabu(state: LocalSearchState, move: Move): Boolean = false
    }

    /** Admit a tabu move that lowers violations or improves a feasible objective without adding violations. */
    data object OrImproving : AspirationCriterion {
        override fun admitsTabu(state: LocalSearchState, move: Move): Boolean {
            val delta = state.netDelta(move)
            if (delta < 0L) return true
            if (state.cost != 0L || delta != 0L) return false
            val objective = state.shaping.objective ?: return false
            return (state.objectiveDelta(objective, move) ?: 0.0) < 0.0
        }
    }
}
