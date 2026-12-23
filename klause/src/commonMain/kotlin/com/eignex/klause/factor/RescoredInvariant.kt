package com.eignex.klause.factor

import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState

// Recomputes its whole degree from the assignment for every query, for factors over a few integers.
internal abstract class RescoredInvariant : Invariant {
    // The degree with integer variable [changed] read as [value], or as assigned when [changed] is negative.
    protected abstract fun score(state: LocalSearchState, changed: Int = -1, value: Long = 0L): Int

    final override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = score(state) != 0

    final override fun violationDegree(state: LocalSearchState, factorId: Int): Int = score(state)

    final override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        score(state, intVar, newValue) - score(state)

    final override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        score(state) - score(state, intVar, oldValue)
}
