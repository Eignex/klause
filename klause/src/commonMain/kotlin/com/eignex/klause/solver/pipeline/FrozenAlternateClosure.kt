package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal fun frozenAlternateClosure(
    source: SourceProofContext,
    center: Sample,
    funding: SourceLpFunding,
    control: ExecutionControl,
    observe: (String, Long) -> Unit,
    bundle: Boolean,
    accept: (Sample, IntArray) -> Boolean,
) {
    val reals = requireNotNull(center.exactReals)
    if (control() || !funding.reserveAllocation(512L + 128L * source.premiseCount)) return
    control.charge(1L + 24L * source.premiseCount + source.coordinateCount)
    val objective = JointCapacityPoseRank.activationObjective(source, control) ?: return
    val hasLink = BooleanArray(center.numIntVars)
    val hasLoad = BooleanArray(center.numIntVars)
    for (premise in source.premises.values) {
        if (control()) return
        val row = premise.inequality
        if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict ||
            !row.rhs.isZero || row.supportSize != 2
        ) continue
        val terms = row.coefficients.entries
        val binary = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
        val real = terms.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
        if (binary.value >= BigFraction.ZERO || real.value <= BigFraction.ZERO) continue
        val column = binary.key.id
        if (column !in hasLink.indices || real.key.id !in reals.indices) continue
        hasLink[column] = true
        if (!reals[real.key.id].isZero) hasLoad[column] = true
    }
    val choices = objective.costs.entries.filter { (column, cost) ->
        column in hasLink.indices && hasLink[column] && !hasLoad[column] &&
            cost > BigFraction.ZERO && center.exactIntValue(column) == BIG_ONE
    }.sortedWith { first, second -> second.value.compareTo(first.value) }
    observe("AlternateClosureEligible", choices.size.toLong())
    fun propose(start: Int, end: Int): Boolean {
        val extra = end - start - 1
        if (control() || !funding.reserveAllocation(384L + 96L * (reals.size + center.numIntVars) + 16L * extra)) {
            return false
        }
        control.charge(64L + reals.size + center.numIntVars + 8L * extra)
        val integers = center.ints
        val columns = IntArray(end - start)
        var saving = BigFraction.ZERO
        for (index in start until end) {
            val (column, cost) = choices[index]
            columns[index - start] = column
            integers[column] = 0L
            saving += cost
        }
        val values = reals.toMutableList()
        values[objective.column] += saving * objective.coefficient.reciprocal()
        val candidate = center.copy(ints = integers, exactInts = null, exactReals = values,
            reals = DoubleArray(values.size) { values[it].toDouble() })
        observe("AlternateClosureChecks", 1L)
        if (extra > 0) observe("BundleChecks", 1L)
        return accept(candidate, columns)
    }

    if (bundle) {
        var size = choices.size
        while (size > 1 && !control()) {
            if (propose(0, size)) return
            size /= 2
        }
    }
    for (index in choices.indices) {
        if (control() || propose(index, index + 1)) return
    }
}
