package com.eignex.klause.lp

import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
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
    var scale = adjustedBound.abs()
    for (c in coeffs) {
        val magnitude = c.abs()
        if (magnitude > scale) scale = magnitude
    }
    if (scale < BIG_ONE) scale = BIG_ONE
    val coefficients = List(size) { BigFraction.of(coeffs[it], scale) }
    val rhs = BigFraction.of(adjustedBound, scale)
    if (!rhs.projectsToDouble() || coefficients.any { !it.projectsToDouble() }) return null
    return NumericalLinearRow(coefficients, rhs)
}

internal fun BigFraction.projectsToDouble(): Boolean {
    val value = toDouble()
    return value.isFinite() && (isZero || value != 0.0)
}
