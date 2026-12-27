package com.eignex.klause.localsearch

internal interface SteppedIntInvariant : Invariant {
    fun initializeSteps(state: LocalSearchState, factorId: Int): Sequence<Unit> = sequence {
        initialize(state, factorId)
    }

    fun applyIntSetSteps(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Sequence<Unit>
}

internal object LocalSearchScoringInterrupted : RuntimeException()
