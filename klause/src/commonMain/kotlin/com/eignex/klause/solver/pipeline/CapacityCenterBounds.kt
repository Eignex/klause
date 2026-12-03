package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun projectCapacityCenterBounds(
    source: SourceProofContext,
    sample: Sample,
    funding: SourceLpFunding,
    control: ExecutionControl,
    arithmetic: CapacityClosureArithmetic,
    observe: (String, Long) -> Unit,
): Sample? {
    val size = sample.numRealVars
    if (control() || !funding.reserveAllocation(256L + 96L * size)) return null
    val values = requireNotNull(sample.exactReals).toMutableList()
    var changed = 0L
    fun restrict(coordinate: SourceCoordinate, bound: BigFraction, upper: Boolean) {
        if (coordinate.kind != SourceCoordinate.Kind.Real) return
        val current = values[coordinate.id]
        val comparison = arithmetic.compare(current, bound)
        if (if (upper) comparison > 0 else comparison < 0) {
            values[coordinate.id] = bound
            changed++
        }
    }

    source.scope.condition.forEachNumericBound { coordinate, bound, upper ->
        control.charge(1L)
        restrict(coordinate, bound, upper)
    }
    for (premise in source.premises.values) {
        if (control()) return null
        val row = premise.inequality
        if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.supportSize != 1 || row.strict) continue
        val (coordinate, coefficient) = row.coefficients.entries.single()
        if (coordinate.kind != SourceCoordinate.Kind.Real || coefficient.isZero) continue
        control.charge(8L)
        restrict(coordinate, arithmetic.divide(row.rhs, coefficient), coefficient.signum() > 0)
    }
    observe("ProjectedRealBounds", changed)
    if (changed == 0L) return null
    val approx = DoubleArray(size) { arithmetic.rounded(values[it]) }
    return if (approx.any { !it.isFinite() }) null else sample.copy(reals = approx, exactReals = values)
}
