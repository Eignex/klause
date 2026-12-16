package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceFunctionResult
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.integerPower
import com.eignex.klause.lowering.logarithmicDeclarationPower
import com.eignex.klause.lowering.positiveRationalPower
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.isZero

internal fun QuadraticSourceBuilder.finishMipFunctionSource(
    rows: List<LinearSourceRow>,
    objective: LinearSourceObjective?,
    extensions: List<LinearSourceExtension>,
    functions: List<MipFunctionalConstraint>,
    stop: ExecutionControl,
    expressions: MipExpressionSections? = null,
): QuadraticSourceProblem? {
    if (functions.isEmpty() && expressions == null) return finish(rows, objective, extensions = extensions)
    return try {
        val capture = MipNumericalExpressionCapture(this, stop)
        val results = functions.filterIsInstance<MipFunctionalConstraint.Nonlinear>().map { relation ->
            SourceFunctionResult(requireNotNull(column(relation.result)), capture.capture(relation.expression))
        }
        val nonlinear = results.map { relation ->
            val terms = listOf(LinearSourceTerm(relation.result, SemanticRational.ONE),
                LinearSourceTerm(relation.expected, SemanticRational.ofLong(-1L)))
            LinearSourceRow(terms, SemanticRational.ZERO, SemanticRational.ZERO)
        }
        val expressionRows = expressions?.rows.orEmpty().map { row ->
            val term = LinearSourceTerm(capture.capture(row.expression), SemanticRational.ONE)
            LinearSourceRow(listOf(term), row.bound.takeUnless { row.relation == PolynomialRelation.LE },
                row.bound.takeUnless { row.relation == PolynomialRelation.GE })
        }
        val originalRows = rows + expressionRows + nonlinear
        val originalObjective = expressions?.objective?.let { expression ->
            capture.objective(expression, requireNotNull(objective))
        } ?: objective
        val originalExtensions = extensions + capture.domains
        val original = finish(
            originalRows, originalObjective, extensions = originalExtensions, functionResults = results,
        )
        val univariate = functions.filterNot { it is MipFunctionalConstraint.Nonlinear }
        if (univariate.isEmpty()) original else {
            val functionRows = mipNumericalFunctionRows(univariate, stop) ?: return null
            finish(
                originalRows + functionRows.map { it.row }, originalObjective, original,
                functionRows.map { it.function }, originalExtensions,
            )
        }
    } catch (_: PolynomialSourceInterrupted) {
        null
    }
}

private fun QuadraticSourceBuilder.mipNumericalFunctionRows(
    relations: List<MipFunctionalConstraint>,
    stop: ExecutionControl,
): List<MipNumericalFunctionRow>? = relations.map { relation ->
    stop.charge(1L)
    if (stop()) return null
    val row = when (relation) {
        is MipFunctionalConstraint.Nonlinear -> error("nonlinear expression belongs to the original source graph")
        is MipFunctionalConstraint.EuclideanNorm -> euclideanNormRow(relation, stop)
        is MipFunctionalConstraint.Univariate -> relation.polynomial()?.let { polynomialRow(it, stop) }
            ?: relation.rationalPower()?.let { rationalPowerRow(it, stop) }
            ?: relation.exponential()?.let { exponentialRow(it) }
            ?: relation.logarithm()?.let { logarithmRow(it) }
            ?: relation.logistic()?.let { logisticRow(it) }
            ?: relation.circular()?.let { circularRow(it) }
    }
    row ?: return null
}

private fun QuadraticSourceBuilder.exponentialRow(function: MipAnalyticFunction): MipNumericalFunctionRow {
    val input = requireNotNull(column(function.input))
    val result = requireNotNull(column(function.result))
    val base = function.base
    val expected = when (base) {
        null -> exponential(input)
        BigFraction.ONE -> affine(emptyList(), SemanticRational.ONE)
        else -> exponential(product(input, logarithm(affine(emptyList(), SemanticRational.fromFraction(base)))))
    }
    return functionRow(SourceExponentialFunction(input, result, expected, base))
}

private fun QuadraticSourceBuilder.logarithmRow(function: MipAnalyticFunction): MipNumericalFunctionRow {
    val input = requireNotNull(column(function.input))
    val result = requireNotNull(column(function.result))
    val natural = logarithm(input)
    val expected = function.base?.let {
        product(natural, reciprocal(logarithm(affine(emptyList(), SemanticRational.fromFraction(it)))))
    } ?: natural
    return functionRow(SourceLogarithmFunction(input, result, expected, function.base))
}

private fun QuadraticSourceBuilder.logisticRow(function: MipAnalyticFunction): MipNumericalFunctionRow {
    val input = requireNotNull(column(function.input))
    val result = requireNotNull(column(function.result))
    return functionRow(SourceLogisticFunction(input, result, logistic(input)))
}

internal fun QuadraticSourceBuilder.logistic(input: Int): Int {
    val zero = affine(emptyList(), SemanticRational.ZERO)
    val reflected = affine(listOf(LinearSourceTerm(input, SemanticRational.ofLong(-1L))), SemanticRational.ZERO)
    // At least one exponent is zero, so the normalized denominator is always at least one.
    val direct = exponential(extremum(listOf(input, zero), maximum = false))
    val reverse = exponential(extremum(listOf(reflected, zero), maximum = false))
    val denominator = affine(listOf(LinearSourceTerm(direct, SemanticRational.ONE),
        LinearSourceTerm(reverse, SemanticRational.ONE)), SemanticRational.ZERO)
    constrain(denominator, SemanticRational.ONE, SemanticRational.ofLong(2L))
    return product(direct, reciprocal(denominator))
}

private fun QuadraticSourceBuilder.circularRow(function: MipCircularFunction): MipNumericalFunctionRow {
    val input = requireNotNull(column(function.input))
    val result = requireNotNull(column(function.result))
    val expected = circular(function.function, input)
    return functionRow(SourceCircularFunction(input, result, expected, function.function))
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
        val column = integerPower(requireNotNull(base), degree, stop) ?: return null
        terms += LinearSourceTerm(column, SemanticRational.fromFraction(coefficient))
    }
    val constant = SemanticRational.fromFraction(function.coefficients[BIG_ZERO] ?: BigFraction.ZERO)
    val expected = affine(terms, constant)
    return functionRow(SourcePolynomialFunction(base, result, expected, function.coefficients))
}

private fun QuadraticSourceBuilder.rationalPowerRow(
    function: MipRationalPower,
    stop: ExecutionControl,
): MipNumericalFunctionRow? {
    val base = requireNotNull(column(function.input))
    val result = requireNotNull(column(function.result))
    val exponent = function.exponent
    val negative = exponent.signum() < 0
    if (!negative && exponent.den == BIG_ONE) return null
    constrain(base, lower = SemanticRational.ZERO)
    val logarithmic = logarithmicDeclarationPower(base, exponent)
    val expected = logarithmic ?: run {
        val magnitude = if (negative) exponent.negated() else exponent
        val forward = positiveRationalPower(base, magnitude.num, magnitude.den, stop) ?: return null
        if (negative) reciprocal(forward) else forward
    }
    return functionRow(SourceRationalPower(base, result, expected, exponent, logarithmic != null))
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
