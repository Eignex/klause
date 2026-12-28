package com.eignex.klause.factor.scheduling

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.RefinedViolationInvariant

// Everything delegates to a unit-capacity CumulativeInvariant, except that the optional form declines feasible seeding.
internal class DisjunctiveInvariant(
    private val presents: IntArray,
    private val cumulativeBacking: CumulativeInvariant,
) : RefinedViolationInvariant by cumulativeBacking {

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean =
        presents.isEmpty() && cumulativeBacking.seedFeasible(state, factorId)
}
