package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

private const val TRY_GROUPED_CAPACITY_CLOSURES = false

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
        observe: (String, Long) -> Unit, accept: (Sample) -> Boolean,
    ) {
        val reals = requireNotNull(center.exactReals)
        if (TRY_GROUPED_CAPACITY_CLOSURES && tryGrouped(center, reals, funding, control, observe, accept)) return
        for (activation in ordered) {
            if (control()) return
            control.charge(1L + activation.reals.size)
            if (center.exactIntValue(activation.column) != BIG_ONE || activation.reals.any { !reals[it].isZero }) {
                continue
            }
            if (!funding.reserveAllocation(384L + 96L * (reals.size + center.numIntVars))) return
            control.charge(64L + reals.size + center.numIntVars)
            val integers = center.ints
            integers[activation.column] = 0L
            val values = reals.toMutableList()
            values[objective.column] += activation.cost * objective.coefficient.reciprocal()
            val candidate = center.copy(ints = integers, exactInts = null, exactReals = values,
                reals = DoubleArray(values.size) { values[it].toDouble() })
            observe("CandidateChecks", 1L)
            if (accept(candidate)) {
                observe("AcceptedClosures", 1L)
                return
            }
        }
    }

    private fun tryGrouped(
        center: Sample,
        reals: List<BigFraction>,
        funding: SourceLpFunding,
        control: ExecutionControl,
        observe: (String, Long) -> Unit,
        accept: (Sample) -> Boolean,
    ): Boolean {
        if (control() || !funding.reserveAllocation(256L + 16L * ordered.size)) return false
        val choices = buildList {
            for (activation in ordered) {
                if (control()) return false
                control.charge(1L + activation.reals.size)
                if (center.exactIntValue(activation.column) == BIG_ONE && activation.reals.all { reals[it].isZero }) {
                    add(activation)
                }
            }
        }
        var size = choices.size
        while (size > 1) {
            val vectors = reals.size + center.numIntVars
            if (control() || !funding.reserveAllocation(384L + 96L * vectors + 16L * size)) return false
            control.charge(64L + vectors + 8L * size)
            val integers = center.ints
            val values = reals.toMutableList()
            var saving = BigFraction.ZERO
            for (i in 0 until size) {
                val activation = choices[i]
                integers[activation.column] = 0L
                saving += activation.cost
            }
            values[objective.column] += saving * objective.coefficient.reciprocal()
            val candidate = center.copy(ints = integers, exactInts = null, exactReals = values,
                reals = DoubleArray(values.size) { values[it].toDouble() })
            observe("CandidateChecks", 1L)
            observe("GroupedCandidateChecks", 1L)
            if (accept(candidate)) {
                observe("AcceptedClosures", size.toLong())
                return true
            }
            size /= 2
        }
        return false
    }

    companion object {
        fun capture(source: SourceProofContext, offer: Sample, funding: SourceLpFunding,
            control: ExecutionControl,
        ): UnloadedCapacityClosures? {
            if (control() || !funding.reserveAllocation(512L + 128L * source.premiseCount)) return null
            control.charge(1L + 24L * source.premiseCount + source.coordinateCount)
            val objective = JointCapacityPoseRank.activationObjective(source, control) ?: return null
            val links = linkedMapOf<Int, MutableSet<Int>>()
            for (premise in source.premises.values) {
                if (control()) return null
                val row = premise.inequality
                if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict ||
                    !row.rhs.isZero || row.supportSize != 2
                ) continue
                val terms = row.coefficients.entries
                val binary = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
                val real = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
                if (binary.value >= BigFraction.ZERO || real.value <= BigFraction.ZERO) continue
                val column = binary.key.id
                if (column !in 0 until offer.numIntVars || real.key.id !in 0 until offer.numRealVars) continue
                links.getOrPut(column, ::linkedSetOf).add(real.key.id)
            }
            val ordered = objective.costs.mapNotNull { (column, cost) ->
                val reals = links[column]?.takeIf { it.size > 1 }
                if (reals != null && cost > BigFraction.ZERO) Activation(column, reals, cost) else null
            }.sortedWith { first, second -> second.cost.compareTo(first.cost) }
            return if (ordered.isEmpty()) null else UnloadedCapacityClosures(objective, ordered)
        }
    }
}
