package com.eignex.klause.lp

import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.unaryMinus

internal class NumericalLinearRow(val coefficients: List<BigFraction>, val rhs: BigFraction)

internal interface ExactRelaxationBuilder : RelaxationBuilder {
    val assertedRowsOnly: Boolean get() = false

    fun exactRow(columns: IntArray, row: NumericalLinearRow, op: LinearOp, activatorLit: Int = Lit.NONE)

    fun integerRange(
        columns: IntArray,
        coefficients: LongArray,
        lower: Long,
        upper: Long,
        activatorLit: Int = Lit.NONE,
    ): Boolean

    fun exactRange(columns: IntArray, row: NumericalLinearRange, activatorLit: Int = Lit.NONE): Boolean

    fun realRange(columns: IntArray, coefficients: DoubleArray, lower: Double, upper: Double)
}

internal fun LinearRow.numericalRow(): NumericalLinearRow? {
    if (relation == LinearOp.NE) return null
    val constants = constants as? IntegralConstants ?: return null
    var adjustedBound = constants.exactBound
    val coeffs = Array(size) { index ->
        val c = constants.exactCoeff(index)
        val reference = ref(index)
        if (Term.isBool(reference) && !Lit.isPositive(Term.lit(reference))) {
            adjustedBound -= c
            -c
        } else {
            c
        }
    }
    return normalizedRow(coeffs, adjustedBound)
}

// Scales an integral row to unit magnitude, or null when a value has no finite nonzero double.
internal fun normalizedRow(coefficients: Array<BigInt>, bound: BigInt): NumericalLinearRow? {
    var scale = bound.abs()
    for (c in coefficients) {
        val magnitude = c.abs()
        if (magnitude > scale) scale = magnitude
    }
    if (scale < BIG_ONE) scale = BIG_ONE
    val scaled = coefficients.map { BigFraction.of(it, scale) }
    val rhs = BigFraction.of(bound, scale)
    if (!rhs.projectsToDouble() || scaled.any { !it.projectsToDouble() }) return null
    return NumericalLinearRow(scaled, rhs)
}

internal fun BigFraction.projectsToDouble(): Boolean {
    val value = toDouble()
    return value.isFinite() && (isZero || value != 0.0)
}
