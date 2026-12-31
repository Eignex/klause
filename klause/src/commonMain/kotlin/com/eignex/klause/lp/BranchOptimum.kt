package com.eignex.klause.lp

import com.eignex.util.numbers.BigFraction

internal sealed interface BranchOptimum {
    // The objective decreases without limit along [direction].
    data class Unbounded(val direction: List<BigFraction>) : BranchOptimum
    data class Attained(val point: List<BigFraction>, val objective: BigFraction) : BranchOptimum
    data class Limit(val bound: BigFraction) : BranchOptimum
    data object Undecided : BranchOptimum

    // The same optimum of an objective that is larger by a constant.
    fun shifted(offset: BigFraction): BranchOptimum = when (this) {
        is Attained -> Attained(point, objective + offset)
        is Limit -> Limit(bound + offset)
        is Unbounded, Undecided -> this
    }
}
