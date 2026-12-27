package com.eignex.klause.factor.scheduling

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.RefinedViolationInvariant

// Everything delegates to a unit-capacity CumulativeInvariant, except that the optional form declines feasible seeding.
internal class DisjunctiveInvariant(
    private val presents: IntArray,
    private val cumulativeBacking: CumulativeInvariant,
) : RefinedViolationInvariant {

    override fun initialize(state: LocalSearchState, factorId: Int) = cumulativeBacking.initialize(state, factorId)

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        cumulativeBacking.isViolated(state, factorId)

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        cumulativeBacking.violationDegree(state, factorId)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        cumulativeBacking.deltaIfIntSet(state, factorId, intVar, newValue)

    override fun refinedDeltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Double =
        cumulativeBacking.refinedDeltaIfIntSet(state, factorId, intVar, newValue)

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        cumulativeBacking.applyIntSet(state, factorId, intVar, oldValue)

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        cumulativeBacking.deltaIfBoolFlipped(state, factorId, boolVar)

    override fun refinedDeltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Double =
        cumulativeBacking.refinedDeltaIfBoolFlipped(state, factorId, boolVar)

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        cumulativeBacking.applyBoolFlip(state, factorId, boolVar)

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) =
        cumulativeBacking.proposeRepairMoves(state, factorId, sink)

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) =
        cumulativeBacking.proposeStructuredMoves(state, factorId, sink)

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean =
        presents.isEmpty() && cumulativeBacking.seedFeasible(state, factorId)
}
