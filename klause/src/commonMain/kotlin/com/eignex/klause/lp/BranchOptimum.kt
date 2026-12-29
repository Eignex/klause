package com.eignex.klause.lp

import com.eignex.util.numbers.BigFraction

internal sealed interface BranchOptimum {
    data object Unbounded : BranchOptimum
    data class Attained(val point: List<BigFraction>, val objective: BigFraction) : BranchOptimum
    data class Limit(val bound: BigFraction) : BranchOptimum
    data object Undecided : BranchOptimum

    // The same optimum of an objective that is larger by a constant.
    fun shifted(offset: BigFraction): BranchOptimum = when (this) {
        is Attained -> Attained(point, objective + offset)
        is Limit -> Limit(bound + offset)
        Unbounded, Undecided -> this
    }
}
