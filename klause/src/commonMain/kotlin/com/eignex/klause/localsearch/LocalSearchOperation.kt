package com.eignex.klause.localsearch

import com.eignex.klause.util.WorkMeter

internal interface SteppedIntInvariant : Invariant {
    fun initializeSteps(state: LocalSearchState, factorId: Int, work: WorkMeter? = null): Sequence<Unit> = sequence {
        initialize(state, factorId)
    }

    fun applyIntSetSteps(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Sequence<Unit>
}

// Counts elementary operations across a resumable local-search sequence and flushes charges on each yield.
internal class LocalSearchStepBatch(private val work: WorkMeter? = null) {
    private var pending = 0

    fun isFull(): Boolean {
        if (++pending < LOCAL_SEARCH_OPERATION_BATCH) return false
        flush()
        return true
    }

    fun flush() {
        if (pending > 0) {
            work?.charge(pending.toLong())
            pending = 0
        }
    }
}

internal object LocalSearchScoringInterrupted : RuntimeException()
