package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceElementaryFunction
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
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.positiveRationalPower
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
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
        val nonlinear = results.map { equalityRow(it.result, it.expected) }
        val expressionRows = expressions?.rows.orEmpty().map { row ->
            val term = LinearSourceTerm(capture.capture(row.expression), SemanticRational.ONE)
            val bound = SemanticRational.fromFraction(row.bound.toFraction { stop.polynomialSourceCheckpoint(it) })
            LinearSourceRow(listOf(term), bound.takeUnless { row.relation == PolynomialRelation.LE },
                bound.takeUnless { row.relation == PolynomialRelation.GE })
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
            val numerical = mipNumericalFunctions(univariate, stop) ?: return null
            val functionRows = numerical.map { equalityRow(it.result, it.expected) }
            finish(originalRows + functionRows, originalObjective, original, numerical, originalExtensions)
        }
    } catch (_: PolynomialSourceInterrupted) {
        null
    }
}

private fun QuadraticSourceBuilder.mipNumericalFunctions(
    relations: List<MipFunctionalConstraint>,
    stop: ExecutionControl,
): List<SourceNumericalFunction>? = relations.map { relation ->
    if (stop.stoppedAfter()) return null
    val function = when (relation) {
        is MipFunctionalConstraint.Nonlinear -> error("nonlinear expression belongs to the original source graph")
        is MipFunctionalConstraint.EuclideanNorm -> euclideanNorm(relation, stop)
        is MipFunctionalConstraint.Univariate -> univariate(relation, stop)
    }
    function ?: return null
}

private fun QuadraticSourceBuilder.univariate(
    relation: MipFunctionalConstraint.Univariate,
    stop: ExecutionControl,
): SourceNumericalFunction? {
    val result = requireNotNull(column(relation.result))
    // Only a constant polynomial has no input.
    val input = relation.input?.let { requireNotNull(column(it)) }
        ?: return polynomial(null, result, relation.materializePolynomial(stop), stop)
    fun circularFunction(function: CircularFunction) =
        SourceCircularFunction(input, result, circular(function, input), function)
    return when (relation.kind) {
        MipFunctionKind.POLY -> polynomial(input, result, relation.materializePolynomial(stop), stop)
        MipFunctionKind.POW -> {
            val exponent = relation.materializeParameter(stop)
            if (exponent.isInteger && exponent.signum() >= 0) {
                polynomial(input, result, mapOf(exponent.num to BigFraction.ONE), stop)
            } else rationalPower(input, result, exponent, stop)
        }
        MipFunctionKind.EXP -> SourceExponentialFunction(input, result, exponential(input))
        MipFunctionKind.EXPA -> {
            val scale = relation.materializeParameter(stop)
            val expected = if (scale == BigFraction.ONE) affine(emptyList(), SemanticRational.ONE)
            else exponential(product(input, logarithm(constant(scale))))
            SourceExponentialFunction(input, result, expected, scale)
        }
        MipFunctionKind.LOG -> SourceLogarithmFunction(input, result, logarithm(input))
        MipFunctionKind.LOGA -> {
            val scale = relation.materializeParameter(stop)
            val expected = product(logarithm(input), reciprocal(logarithm(constant(scale))))
            SourceLogarithmFunction(input, result, expected, scale)
        }
        MipFunctionKind.LOGISTIC -> SourceLogisticFunction(input, result, logistic(input))
        MipFunctionKind.SIN -> circularFunction(CircularFunction.SIN)
        MipFunctionKind.COS -> circularFunction(CircularFunction.COS)
        MipFunctionKind.TAN -> circularFunction(CircularFunction.TAN)
    }
}

private fun QuadraticSourceBuilder.constant(value: BigFraction): Int =
    affine(emptyList(), SemanticRational.fromFraction(value))

internal fun QuadraticSourceBuilder.logistic(input: Int): Int =
    elementary(SourceElementaryFunction.LOGISTIC, input)

private fun QuadraticSourceBuilder.polynomial(
    base: Int?,
    result: Int,
    coefficients: Map<BigInt, BigFraction>,
    stop: ExecutionControl,
): SourceNumericalFunction? {
    val terms = ArrayList<LinearSourceTerm>()
    for ((degree, coefficient) in coefficients) {
        if (stop.stoppedAfter()) return null
        if (degree.isZero() || coefficient.isZero) continue
        val column = integerPower(requireNotNull(base), degree, stop) ?: return null
        terms += LinearSourceTerm(column, SemanticRational.fromFraction(coefficient))
    }
    val expected = affine(terms, SemanticRational.fromFraction(coefficients[BIG_ZERO] ?: BigFraction.ZERO))
    return SourcePolynomialFunction(base, result, expected, coefficients)
}

private fun QuadraticSourceBuilder.rationalPower(
    base: Int,
    result: Int,
    exponent: BigFraction,
    stop: ExecutionControl,
): SourceNumericalFunction? {
    val negative = exponent.signum() < 0
    constrain(base, lower = SemanticRational.ZERO)
    val logarithmic = logarithmicDeclarationPower(base, exponent)
    val expected = logarithmic ?: run {
        val magnitude = if (negative) exponent.negated() else exponent
        val forward = positiveRationalPower(base, magnitude.num, magnitude.den, stop) ?: return null
        if (negative) reciprocal(forward) else forward
    }
    return SourceRationalPower(base, result, expected, exponent, logarithmic != null)
}

private fun QuadraticSourceBuilder.euclideanNorm(
    relation: MipFunctionalConstraint.EuclideanNorm,
    stop: ExecutionControl,
): SourceNumericalFunction? {
    val result = requireNotNull(column(relation.result))
    val inputs = relation.inputs.map { requireNotNull(column(it)) }
    val squares = inputs.map { input ->
        if (stop.stoppedAfter()) return null
        LinearSourceTerm(product(input, input), SemanticRational.ONE)
    }
    val expected = principalRoot(affine(squares, SemanticRational.ZERO))
    return SourceEuclideanNorm(result, expected, inputs)
}

private fun equalityRow(result: Int, expected: Int): LinearSourceRow {
    val terms = listOf(LinearSourceTerm(result, SemanticRational.ONE),
        LinearSourceTerm(expected, SemanticRational.ofLong(-1L)))
    return LinearSourceRow(terms, SemanticRational.ZERO, SemanticRational.ZERO)
}
