package com.eignex.klause.factor.arithmetic

import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink

// An invariant scored directly from the assignment; `changed` reads as `value` for a move not yet applied.
internal abstract class RealScoreInvariant : Invariant {
    protected abstract fun score(state: LocalSearchState, changed: Int = -1, value: Double = 0.0): Int

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = score(state) != 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = score(state)

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int =
        score(state, realVar, newValue) - score(state)

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int =
        score(state) - score(state, realVar, oldValue)

    protected fun MoveSink.propose(state: LocalSearchState, variable: Int, value: Double, maximumScore: Int) {
        if (value.isFinite() && value != state.assignment.realValue(variable) &&
            value >= state.problem.realLower[variable] && value <= state.problem.realUpper[variable] &&
            score(state, variable, value) <= maximumScore
        ) addRealSet(variable, value)
    }
}
