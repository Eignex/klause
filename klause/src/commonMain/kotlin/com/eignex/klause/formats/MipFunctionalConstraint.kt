package com.eignex.klause.formats

import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.unaryMinus

internal enum class MipFunctionKind {
    POLY,
    POW,
    EXP,
    EXPA,
    LOG,
    LOGA,
    LOGISTIC,
    SIN,
    COS,
    TAN,
}

internal sealed interface MipFunctionalConstraint {
    fun formula(capture: MipExactExpressionCapture): TranscendentalFormula

    class Nonlinear(val result: String, val expression: MipExpressionTree) : MipFunctionalConstraint {
        override fun formula(capture: MipExactExpressionCapture): TranscendentalFormula =
            functionEquality(capture.column(result), capture.capture(expression))
    }

    class EuclideanNorm(val result: String, val inputs: List<String>) :
        MipFunctionalConstraint {
        override fun formula(capture: MipExactExpressionCapture): TranscendentalFormula {
            val column = capture.column
            val y = column(result)
            val squares = TranscendentalExpression.Sum(inputs.map { TranscendentalExpression.Power(column(it), 2) })
            return TranscendentalFormula.And(listOf(
                TranscendentalFormula.Atom(y, PolynomialRelation.GE, ZERO),
                functionEquality(TranscendentalExpression.Power(y, 2), squares),
            ))
        }
    }

    class Univariate(
        private val kind: MipFunctionKind,
        private val input: String?,
        private val result: String,
        private val parameter: SourceNumber? = null,
        private val polynomial: List<Pair<SourceNumber, SourceNumber>> = emptyList(),
        private val projectPolynomial: ((BigFraction) -> BigFraction)? = null,
    ) : MipFunctionalConstraint {
        private fun SourceNumber.materialize(stop: ExecutionControl): BigFraction =
            toFraction { stop.polynomialSourceCheckpoint(it) }

        fun exponential(stop: ExecutionControl): MipAnalyticFunction? = when (kind) {
            MipFunctionKind.EXP -> MipAnalyticFunction(requireNotNull(input), result)
            MipFunctionKind.EXPA ->
                MipAnalyticFunction(requireNotNull(input), result, requireNotNull(parameter).materialize(stop))
            else -> null
        }

        fun logarithm(stop: ExecutionControl): MipAnalyticFunction? = when (kind) {
            MipFunctionKind.LOG -> MipAnalyticFunction(requireNotNull(input), result)
            MipFunctionKind.LOGA ->
                MipAnalyticFunction(requireNotNull(input), result, requireNotNull(parameter).materialize(stop))
            else -> null
        }

        fun logistic(): MipAnalyticFunction? =
            if (kind == MipFunctionKind.LOGISTIC) MipAnalyticFunction(requireNotNull(input), result) else null

        fun circular(): MipCircularFunction? {
            val function = when (kind) {
                MipFunctionKind.SIN -> CircularFunction.SIN
                MipFunctionKind.COS -> CircularFunction.COS
                MipFunctionKind.TAN -> CircularFunction.TAN
                else -> return null
            }
            return MipCircularFunction(requireNotNull(input), result, function)
        }

        fun rationalPower(stop: ExecutionControl): MipRationalPower? {
            if (kind != MipFunctionKind.POW) return null
            return MipRationalPower(requireNotNull(input), result, requireNotNull(parameter).materialize(stop))
        }

        fun polynomial(stop: ExecutionControl): MipPolynomialFunction? {
            val coefficients = when (kind) {
                MipFunctionKind.POLY -> materializePolynomial(stop)
                MipFunctionKind.POW -> {
                    val exponent = requireNotNull(parameter).materialize(stop)
                    if (!exponent.isInteger || exponent.signum() < 0) return null
                    mapOf(exponent.num to BigFraction.ONE)
                }
                else -> return null
            }
            return MipPolynomialFunction(input, result, coefficients)
        }

        private fun materializePolynomial(stop: ExecutionControl): Map<BigInt, BigFraction> {
            val sums = LinkedHashMap<BigInt, BigFraction>()
            for ((rawDegree, rawCoeff) in polynomial) {
                stop.polynomialSourceCheckpoint(1L)
                val degree = rawDegree.materialize(stop).num
                val coeff = rawCoeff.materialize(stop)
                sums[degree] = (sums[degree] ?: BigFraction.ZERO) + coeff
            }
            val project = projectPolynomial ?: return sums
            return sums.mapValues { project(it.value) }
        }

        override fun formula(capture: MipExactExpressionCapture): TranscendentalFormula {
            val stop = capture.stop
            val column = capture.column
            val y = column(result)
            val x = input?.let(column) ?: ZERO
            fun fn(function: TranscendentalFunction, value: TranscendentalExpression = x) =
                TranscendentalExpression.Function(function, value)
            fun apply(function: TranscendentalFunction) = functionEquality(y, fn(function))
            fun logBase() = fn(
                TranscendentalFunction.LOG,
                functionConstant(requireNotNull(parameter).materialize(stop)),
            )
            return when (kind) {
                MipFunctionKind.EXP -> apply(TranscendentalFunction.EXP)
                MipFunctionKind.LOG -> apply(TranscendentalFunction.LOG)
                MipFunctionKind.SIN -> apply(TranscendentalFunction.SIN)
                MipFunctionKind.COS -> apply(TranscendentalFunction.COS)
                MipFunctionKind.EXPA -> functionEquality(y, fn(TranscendentalFunction.EXP, product(logBase(), x)))
                MipFunctionKind.LOGA -> functionEquality(product(y, logBase()), fn(TranscendentalFunction.LOG))
                MipFunctionKind.LOGISTIC -> {
                    val reversed = product(functionConstant(BigFraction.MINUS_ONE), x)
                    val exponent = fn(TranscendentalFunction.EXP, reversed)
                    val denominator = TranscendentalExpression.Sum(listOf(ONE, exponent))
                    functionEquality(product(y, denominator), ONE)
                }

                MipFunctionKind.TAN -> {
                    val cosine = fn(TranscendentalFunction.COS)
                    TranscendentalFormula.And(listOf(TranscendentalFormula.Not(functionEquality(cosine, ZERO)),
                        functionEquality(product(y, cosine), fn(TranscendentalFunction.SIN))))
                }

                MipFunctionKind.POLY -> functionEquality(
                    y,
                    TranscendentalExpression.Sum(materializePolynomial(stop).map { (degree, c) ->
                        product(functionConstant(c), widePower(x, degree))
                    }),
                )
                MipFunctionKind.POW -> rationalPower(y, x, requireNotNull(parameter).materialize(stop))
            }
        }
    }
}

internal data class MipPolynomialFunction(
    val input: String?,
    val result: String,
    val coefficients: Map<BigInt, BigFraction>,
)

internal data class MipRationalPower(val input: String, val result: String, val exponent: BigFraction)

internal data class MipAnalyticFunction(val input: String, val result: String, val base: BigFraction? = null)

internal data class MipCircularFunction(val input: String, val result: String, val function: CircularFunction)

internal fun mipFunctionKind(name: String): MipFunctionKind? = MipFunctionKind.entries.firstOrNull { it.name == name }
internal fun validateMipFunctionBase(base: SourceNumber, logarithm: Boolean, error: (String) -> Nothing) {
    if (base.sign <= 0 || (logarithm && base.smallIntOrNull() == 1L)) {
        error("invalid base for a MIP function constraint")
    }
}

internal fun validateMipFunctionMode(value: SourceNumber, error: (String) -> Nothing) {
    when (value.smallIntOrNull()) {
        0L -> error("piecewise approximation of function constraints is unsupported")
        1L, -1L -> Unit
        else -> error("invalid FuncNonlinear value")
    }
}

private fun product(left: TranscendentalExpression, right: TranscendentalExpression): TranscendentalExpression =
    TranscendentalExpression.Product(listOf(left, right))

private val ZERO = functionConstant(BigFraction.ZERO)
private val ONE = functionConstant(BigFraction.ONE)

private fun rationalPower(
    result: TranscendentalExpression,
    base: TranscendentalExpression,
    exponent: BigFraction,
): TranscendentalFormula {
    val negative = exponent.signum() < 0
    val integer = exponent.isInteger
    val basePower = widePower(base, if (negative) -exponent.num else exponent.num)
    val resultPower = widePower(result, exponent.den)
    val equality = if (negative) functionEquality(product(resultPower, basePower), ONE)
    else functionEquality(resultPower, basePower)
    return when {
        !negative && integer -> equality
        integer -> TranscendentalFormula.And(listOf(equality,
            TranscendentalFormula.Atom(base, PolynomialRelation.GT, ZERO)))
        else -> TranscendentalFormula.And(listOf(equality,
            TranscendentalFormula.Atom(base, if (negative) PolynomialRelation.GT else PolynomialRelation.GE, ZERO),
            TranscendentalFormula.Atom(result, PolynomialRelation.GE, ZERO)))
    }
}

internal fun widePower(base: TranscendentalExpression, exponent: BigInt): TranscendentalExpression {
    val digits = exponent.toString()
    digits.toIntOrNull()?.let { return TranscendentalExpression.Power(base, it) }
    return digits.fold(ONE as TranscendentalExpression) { previous, digit ->
        product(TranscendentalExpression.Power(previous, 10), TranscendentalExpression.Power(base, digit.digitToInt()))
    }
}

internal fun mipFunctionalNorm(
    type: MipGeneralType,
    result: String,
    arguments: List<MipGeneralArgument>,
    error: (String) -> Nothing,
): MipFunctionalConstraint.EuclideanNorm? {
    if (type != MipGeneralType.EUCLIDEAN_NORM) return null
    val inputs = arguments.map {
        (it as? MipGeneralArgument.Column)?.name ?: error("NORM operands must be columns")
    }
    if (inputs.isEmpty() || inputs.toSet().size != inputs.size) error("NORM requires distinct input columns")
    return MipFunctionalConstraint.EuclideanNorm(result, inputs)
}

internal fun validateMipPolynomialDegree(value: SourceNumber, error: (String) -> Nothing): SourceNumber {
    if (!value.isInteger || value.sign < 0) error("POLY requires nonnegative integer powers")
    return value
}
