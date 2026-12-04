package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourcePremise
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class UnloadedCapacityClosures private constructor(
    private val objective: JointCapacityPoseRank.Companion.ActivationObjective,
    private val ordered: List<Activation>,
) {
    private class Activation(val column: Int, val reals: Set<Int>, val cost: BigFraction)

    fun hasUnloadedOffer(offer: Sample, control: ExecutionControl): Boolean = ordered.any { activation ->
        if (control()) return false
        control.charge(1L + activation.reals.size)
        offer.exactIntValue(activation.column) == BIG_ONE &&
            activation.reals.all { offer.approximateRealValue(it) == 0.0 }
    }

    fun tryFrom(center: Sample, funding: SourceLpFunding, control: ExecutionControl,
        arithmetic: CapacityClosureArithmetic,
        observe: (String, Long) -> Unit, accept: (Sample) -> Boolean,
    ) {
        val reals = requireNotNull(center.exactReals)
        if (control() || !funding.reserveAllocation(256L + 16L * ordered.size)) return
        val choices = buildList {
            for (activation in ordered) {
                if (control()) return
                control.charge(1L + activation.reals.size)
                if (center.exactIntValue(activation.column) == BIG_ONE && activation.reals.all { reals[it].isZero }) {
                    add(activation)
                }
            }
        }

        fun propose(from: Int, end: Int): Boolean {
            val size = end - from
            val vectors = reals.size + center.numIntVars
            if (control() || !funding.reserveAllocation(384L + 96L * vectors + 16L * size)) return false
            control.charge(64L + vectors + 8L * size)
            val integers = center.ints
            var saving = BigFraction.ZERO
            for (i in from until end) {
                val activation = choices[i]
                integers[activation.column] = 0L
                saving = arithmetic.add(saving, activation.cost)
            }
            val values = reals.toMutableList()
            values[objective.column] = arithmetic.add(values[objective.column],
                arithmetic.divide(saving, objective.coefficient))
            val approx = DoubleArray(values.size) { arithmetic.rounded(values[it]) }
            if (approx.any { !it.isFinite() }) return false
            val candidate = center.copy(ints = integers, exactInts = null, exactReals = values, reals = approx)
            observe("CandidateChecks", 1L)
            if (size > 1) observe("GroupedCandidateChecks", 1L)
            if (!accept(candidate)) return false
            observe("AcceptedClosures", size.toLong())
            return true
        }

        var size = choices.size
        while (size > 1 && !control()) {
            if (propose(0, size)) return
            size /= 2
        }
        for (index in choices.indices) {
            if (control() || propose(index, index + 1)) return
        }
    }

    companion object {
        fun capture(source: SourceProofContext, offer: Sample, funding: SourceLpFunding,
            control: ExecutionControl, arithmetic: CapacityClosureArithmetic,
        ): UnloadedCapacityClosures? {
            if (!hasSharedActivation(source, offer, funding, control)) return null
            if (control() || !funding.reserveAllocation(512L + 128L * source.premiseCount)) return null
            control.charge(1L + 24L * source.premiseCount + source.coordinateCount)
            val objectiveCoordinate = source.objective.keys.singleOrNull()
                ?.takeIf { it.kind == SourceCoordinate.Kind.Real } ?: return null
            arithmetic.admit(source.objective.getValue(objectiveCoordinate))
            for (premise in source.premises.values) {
                if (control()) return null
                val row = premise.inequality
                arithmetic.admit(row.rhs)
                if (row.coefficient(objectiveCoordinate) != null) {
                    arithmetic.reserve(512L + 160L * row.supportSize)
                }
                if (!row.forEachCoefficient { _, coefficient ->
                        arithmetic.admit(coefficient)
                        !control()
                    }
                ) return null
            }
            val objective = JointCapacityPoseRank.activationObjective(source, control) ?: return null
            val links = linkedMapOf<Int, MutableSet<Int>>()
            for (premise in source.premises.values) {
                if (control()) return null
                visitLink(premise, offer) { activation, flow ->
                    links.getOrPut(activation, ::linkedSetOf).add(flow)
                }
            }
            val ordered = objective.costs.mapNotNull { (column, cost) ->
                val reals = links[column]?.takeIf { it.size > 1 }
                if (reals != null && cost > BigFraction.ZERO) Activation(column, reals, cost) else null
            }.sortedWith { first, second -> arithmetic.compare(second.cost, first.cost) }
            return if (ordered.isEmpty()) null else UnloadedCapacityClosures(objective, ordered)
        }

        private fun hasSharedActivation(
            source: SourceProofContext, offer: Sample, funding: SourceLpFunding, control: ExecutionControl,
        ): Boolean {
            if (control() || !funding.reserveAllocation(64L + Int.SIZE_BYTES * offer.numIntVars.toLong())) return false
            control.charge(1L + offer.numIntVars)
            val first = IntArray(offer.numIntVars) { -1 }
            var shared = false
            source.allPremises { _, premise ->
                if (control()) return@allPremises false
                control.charge(1L)
                visitLink(premise, offer) { activation, flow ->
                    control.charge(4L)
                    val prior = first[activation]
                    if (prior < 0) first[activation] = flow
                    else if (prior != flow) shared = true
                }
                !shared
            }
            return shared && !control()
        }

        private fun visitLink(premise: SourcePremise, offer: Sample, accept: (Int, Int) -> Unit) {
            val row = premise.inequality
            if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict ||
                !row.rhs.isZero || row.supportSize != 2
            ) return
            var activation = -1
            var flow = -1
            row.forEachCoefficient { coordinate, coefficient ->
                when (coordinate.kind) {
                    SourceCoordinate.Kind.Integer -> if (coefficient.signum() < 0) activation = coordinate.id
                    SourceCoordinate.Kind.Real -> if (coefficient.signum() > 0) flow = coordinate.id
                    SourceCoordinate.Kind.Boolean -> Unit
                }
                true
            }
            if (activation in 0 until offer.numIntVars && flow in 0 until offer.numRealVars) accept(activation, flow)
        }
    }
}
