package com.eignex.klause.lp

import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.compareTo

internal class NumericalLinearRow(val coefficients: List<BigFraction>, val rhs: BigFraction)

internal interface ExactRelaxationBuilder : RelaxationBuilder {
    fun exactRow(columns: IntArray, row: NumericalLinearRow, op: LinearOp, indicator: Int, value: Long)

    fun integerRange(
        columns: IntArray,
        coefficients: LongArray,
        lower: Long,
        upper: Long,
        indicator: Int,
        trigger: Long,
    ): Boolean

    fun exactRange(columns: IntArray, row: NumericalLinearRange, indicator: Int, trigger: Long): Boolean

    fun realRange(columns: IntArray, coefficients: DoubleArray, lower: Double, upper: Double)
}

internal fun LinearRow.numericalRow(): NumericalLinearRow? {
    if (relation == LinearOp.NE) return null
    val constants = constants as? IntegralConstants ?: return null
    var scale = constants.exactBound.abs()
    for (index in 0 until size) {
        val magnitude = constants.exactCoeff(index).abs()
        if (magnitude > scale) scale = magnitude
    }
    if (scale < BIG_ONE) scale = BIG_ONE
    val coefficients = List(size) { BigFraction.of(constants.exactCoeff(it), scale) }
    val rhs = BigFraction.of(constants.exactBound, scale)
    if (!rhs.projectsToDouble() || coefficients.any { !it.projectsToDouble() }) return null
    return NumericalLinearRow(coefficients, rhs)
}

internal fun BigFraction.projectsToDouble(): Boolean {
    val value = toDouble()
    return value.isFinite() && (isZero || value != 0.0)
}
