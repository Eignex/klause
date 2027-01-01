package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
sealed interface BranchOptimum {
    // The objective decreases without limit along [direction].
    @InternalKlauseApi
    data class Unbounded(val direction: List<BigFraction>) : BranchOptimum

    @InternalKlauseApi
    data class Attained(val point: List<BigFraction>, val objective: BigFraction) : BranchOptimum

    @InternalKlauseApi
    data class Limit(val bound: BigFraction) : BranchOptimum

    @InternalKlauseApi
    data object Undecided : BranchOptimum

    // The same optimum of an objective that is larger by a constant.
    fun shifted(offset: BigFraction): BranchOptimum = when (this) {
        is Attained -> Attained(point, objective + offset)
        is Limit -> Limit(bound + offset)
        is Unbounded, Undecided -> this
    }
}
