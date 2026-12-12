package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

internal fun QuadraticSourceBuilder.mipPolynomialRows(
    relations: List<MipFunctionalConstraint>,
    stop: ExecutionControl,
): List<MipPolynomialRow>? = relations.map { relation ->
    stop.charge(1L)
    if (stop()) return null
    val function = relation.polynomial() ?: return null
    val base = function.input?.let { requireNotNull(column(it)) }
    val result = requireNotNull(column(function.result))
    val terms = ArrayList<LinearSourceTerm>()
    for ((degree, coefficient) in function.coefficients) {
        stop.charge(1L)
        if (stop()) return null
        if (degree.isZero() || coefficient.isZero) continue
        val column = powerColumn(requireNotNull(base), degree, stop) ?: return null
        terms += LinearSourceTerm(column, SemanticRational.fromFraction(coefficient))
    }
    val constant = SemanticRational.fromFraction(function.coefficients[BIG_ZERO] ?: BigFraction.ZERO)
    val expected = affine(terms, constant)
    val row = LinearSourceRow(listOf(LinearSourceTerm(result, SemanticRational.ONE),
        LinearSourceTerm(expected, SemanticRational.ofLong(-1L))), SemanticRational.ZERO, SemanticRational.ZERO)
    MipPolynomialRow(row, SourcePolynomialFunction(base, result, function.coefficients))
}

internal data class MipPolynomialRow(val row: LinearSourceRow, val function: SourcePolynomialFunction)

private fun QuadraticSourceBuilder.powerColumn(base: Int, exponent: BigInt, stop: ExecutionControl): Int? {
    var power = base
    var remaining = exponent
    var result: Int? = null
    while (!remaining.isZero()) {
        stop.charge(1L)
        if (stop()) return null
        if ((remaining.toLong() and 1L) != 0L) result = result?.let { product(it, power) } ?: power
        remaining = remaining shr 1
        if (!remaining.isZero()) power = product(power, power)
    }
    return requireNotNull(result)
}
