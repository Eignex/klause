package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal class NumericalLinearRange(
    val coefficients: List<BigFraction>,
    val lower: BigFraction,
    val upper: BigFraction,
)

internal fun ExactLinearInterval.emitExactLpRelaxation(
    builder: RelaxationBuilder,
    indicator: Int = -1,
    trigger: Long = 0L,
) {
    if (builder is ExactRelaxationBuilder && tryEmitRange(builder, indicator, trigger)) return
    for (row in linearForm.rows) row.emitExactLpRelaxation(builder, indicator, trigger)
}

private fun ExactLinearInterval.tryEmitRange(
    builder: ExactRelaxationBuilder,
    indicator: Int,
    trigger: Long,
): Boolean {
    val lower = interval.lower ?: return false
    val upper = interval.upper ?: return false
    if (lower >= upper || interval.lowerStrict || interval.upperStrict) return false
    val columns = IntArray(size) { index ->
        val reference = ref(index)
        if (Term.isInt(reference)) builder.intColumn(Term.intVar(reference))
        else builder.realColumn(Term.realVar(reference)).also { if (it < 0) return false }
    }
    val compact = coefficientStorage as? IntegerConstants
    if (compact != null && lower.fitsLong() && linearForm.rows.all { it.compactRelaxationSupported() }) {
        return builder.integerRange(
            columns, compact.coeffs, lower.toLongExact(), upper.toLongExact(), indicator, trigger,
        )
    }
    val range = numericalRange(lower, upper) ?: return false
    return builder.exactRange(columns, range, indicator, trigger)
}

private fun ExactLinearInterval.numericalRange(lower: BigInt, upper: BigInt): NumericalLinearRange? {
    var scale = BIG_ONE
    for (bound in listOf(lower, upper)) {
        val magnitude = bound.abs()
        if (magnitude > scale) scale = magnitude
    }
    for (index in 0 until size) {
        val magnitude = coefficient(index).abs()
        if (magnitude > scale) scale = magnitude
    }
    val scaledLower = BigFraction.of(lower, scale)
    val scaledUpper = BigFraction.of(upper, scale)
    if (!scaledLower.projectsToDouble() || !scaledUpper.projectsToDouble() ||
        !(scaledUpper - scaledLower).projectsToDouble()
    ) return null
    val scaled = List(size) { BigFraction.of(coefficient(it), scale) }
    if (scaled.any { !it.projectsToDouble() }) return null
    return NumericalLinearRange(scaled, scaledLower, scaledUpper)
}
