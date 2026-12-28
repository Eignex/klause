package com.eignex.klause.factor

import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink

// Recomputes its whole degree from the assignment for every query and keeps no payload.
internal abstract class RescoredInvariant : Invariant {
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
}
