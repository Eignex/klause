package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

internal fun QuadraticSourceBuilder.mipNumericalFunctionRows(
    relations: List<MipFunctionalConstraint>,
    stop: ExecutionControl,
): List<MipNumericalFunctionRow>? = relations.map { relation ->
    stop.charge(1L)
    if (stop()) return null
    val row = when (relation) {
        is MipFunctionalConstraint.EuclideanNorm -> euclideanNormRow(relation, stop)
        is MipFunctionalConstraint.Univariate -> relation.polynomial()?.let { polynomialRow(it, stop) }
    }
    row ?: return null
}

private fun QuadraticSourceBuilder.polynomialRow(
    function: MipPolynomialFunction,
    stop: ExecutionControl,
): MipNumericalFunctionRow? {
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
    return functionRow(SourcePolynomialFunction(base, result, expected, function.coefficients))
}

private fun QuadraticSourceBuilder.euclideanNormRow(
    relation: MipFunctionalConstraint.EuclideanNorm,
    stop: ExecutionControl,
): MipNumericalFunctionRow? {
    val result = requireNotNull(column(relation.result))
    val inputs = relation.inputs.map { requireNotNull(column(it)) }
    val squares = inputs.map { input ->
        stop.charge(1L)
        if (stop()) return null
        LinearSourceTerm(product(input, input), SemanticRational.ONE)
    }
    val expected = principalRoot(affine(squares, SemanticRational.ZERO))
    return functionRow(SourceEuclideanNorm(result, expected, inputs))
}

private fun functionRow(function: SourceNumericalFunction): MipNumericalFunctionRow {
    val terms = listOf(LinearSourceTerm(function.result, SemanticRational.ONE),
        LinearSourceTerm(function.expected, SemanticRational.ofLong(-1L)))
    return MipNumericalFunctionRow(LinearSourceRow(terms, SemanticRational.ZERO, SemanticRational.ZERO), function)
}

internal data class MipNumericalFunctionRow(val row: LinearSourceRow, val function: SourceNumericalFunction)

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
