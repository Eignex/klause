package com.eignex.klause.localsearch

// The assignment is already committed. Fuse payload updates with the exact degree to avoid discarded deltas.
internal interface DegreeUpdatingInvariant : Invariant {
    fun applyBoolFlipDegree(state: LocalSearchState, factorId: Int, boolVar: Int): Int

    fun applyIntSetDegree(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int
}

// An invariant whose compressed violation degree carries a continuous fractional tie-breaker above the soft cap.
// Allows primitive repair scoring to grade both degree and fractional deltas directly without apply-and-revert probes.
internal interface RefinedViolationInvariant : Invariant {
    fun refinedDeltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Double

    fun refinedDeltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Double
}

internal fun cumulativeOverageFraction(rawOverage: Int, softCap: Int): Double {
    val extra = rawOverage.toLong() - softCap
    if (extra <= 0L) return 0.0
    val lower = 1L shl (Long.SIZE_BITS - extra.countLeadingZeroBits() - 1)
    return (extra - lower).toDouble() / lower.toDouble()
}
