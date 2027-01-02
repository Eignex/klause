package com.eignex.klause.localsearch.factor

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.NonChannelingInvariant

// Recomputes its whole degree from the assignment for every query and keeps no payload.
internal abstract class RescoredInvariant : NonChannelingInvariant {
    // The degree with integer variable [changed] read as [value], or as assigned when [changed] is negative.
    protected abstract fun score(state: LocalSearchState, changed: Int = -1, value: Long = 0L): Int

    final override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = score(state) != 0

    final override fun violationDegree(state: LocalSearchState, factorId: Int): Int = score(state)

    final override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, intVar, newValue) - score(state)

    // Proposes setting [variable] to a new value of its domain that scores no worse than [maximumScore].
    protected fun MoveSink.propose(state: LocalSearchState, variable: Int, value: Long, maximumScore: Int) {
        if (value in state.rootDomains[variable] && value != state.assignment.intValue(variable) &&
            score(state, variable, value) <= maximumScore
        ) addChannelingIntSet(state, variable, value)
    }

    // Proposes [limit] for [variable], or the domain end on its allowed side: below it when [lowering].
    protected fun MoveSink.proposeWithin(state: LocalSearchState, variable: Int, limit: Long, lowering: Boolean) {
        val domain = state.rootDomains[variable]
        val end = if (lowering) domain.min else domain.max
        val pick = if (limit in domain) limit else end
        if (if (lowering) pick > limit else pick < limit) return
        if (pick != state.assignment.intValue(variable)) addChannelingIntSet(state, variable, pick)
    }
}
