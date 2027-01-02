package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
sealed interface BranchOptimum {
    val value: BigFraction? get() = when (this) {
        is Attained -> objective
        is Limit -> bound
        is Unbounded, is Undecided -> null
    }

    // A checked proposal can supply its own origin. Otherwise the direction starts at the selecting witness.
    @InternalKlauseApi
    data class Unbounded(val direction: List<BigFraction>, val origin: List<BigFraction>? = null) : BranchOptimum

    @InternalKlauseApi
    data class Attained(val point: List<BigFraction>, val objective: BigFraction) : BranchOptimum

    @InternalKlauseApi
    data class Limit(val bound: BigFraction) : BranchOptimum

    @InternalKlauseApi
    data class Undecided(val reason: ContinuationDecline? = null) : BranchOptimum

    // The same optimum of an objective that is larger by a constant.
    fun shifted(offset: BigFraction): BranchOptimum = when (this) {
        is Attained -> Attained(point, objective + offset)
        is Limit -> Limit(bound + offset)
        is Unbounded, is Undecided -> this
    }
}
