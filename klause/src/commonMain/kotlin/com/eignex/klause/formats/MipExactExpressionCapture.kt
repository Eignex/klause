package com.eignex.klause.formats

import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

internal class MipExactExpressionCapture(
    private val firstAuxiliary: Int,
    val column: (String) -> TranscendentalExpression,
    private val fixedColumn: (String) -> BigFraction?,
    private val stop: ExecutionControl,
    private val columnLower: (Int) -> BigFraction? = { null },
) {
    val domains = ArrayList<TranscendentalFormula>()
    var auxiliaryCount: Int = 0
        private set

    fun capture(tree: MipExpressionTree): TranscendentalExpression = tree.fold(
        { value ->
            stop.polynomialSourceCheckpoint(1L)
            functionConstant(value)
        },
        { name, insidePower ->
            stop.polynomialSourceCheckpoint(1L)
            val fixed = if (insidePower) fixedColumn(name) else null
            fixed?.let(::functionConstant) ?: column(name)
        },
        ::apply,
    )

    private fun auxiliary(): TranscendentalExpression.Variable {
        if (auxiliaryCount == Int.MAX_VALUE - firstAuxiliary) throw PolynomialSourceInterrupted()
        return functionVariable(firstAuxiliary + auxiliaryCount++)
    }

    private fun apply(opcode: MipExpressionOpcode, operands: List<TranscendentalExpression>): TranscendentalExpression {
        stop.polynomialSourceCheckpoint(1L + operands.size)
        fun first() = operands.first()
        fun second() = operands[1]
        return when (opcode) {
            MipExpressionOpcode.PLUS -> sum(operands)
            MipExpressionOpcode.MINUS -> sum(listOf(first(), negate(second())))
            MipExpressionOpcode.MULTIPLY -> product(operands)
            MipExpressionOpcode.DIVIDE -> {
                excludeNearZero(second())
                divide(first(), second())
            }
            MipExpressionOpcode.UMINUS -> negate(first())
            MipExpressionOpcode.SQUARE -> product(listOf(first(), first()))
            MipExpressionOpcode.SQRT -> rationalPower(first(), HALF)
            MipExpressionOpcode.SIN -> function(TranscendentalFunction.SIN, first())
            MipExpressionOpcode.COS -> function(TranscendentalFunction.COS, first())
            MipExpressionOpcode.TAN -> {
                val denominator = function(TranscendentalFunction.COS, first())
                domains += relation(denominator, PolynomialRelation.NE, ZERO)
                divide(function(TranscendentalFunction.SIN, first()), denominator)
            }
            MipExpressionOpcode.POW -> power(first(), second())
            MipExpressionOpcode.EXP -> function(TranscendentalFunction.EXP, first())
            MipExpressionOpcode.LOG, MipExpressionOpcode.LOG2, MipExpressionOpcode.LOG10 ->
                logarithm(first(), opcode)
            MipExpressionOpcode.LOGISTIC -> sigmoid(first(), hyperbolic = false)
            MipExpressionOpcode.TANH -> sigmoid(first(), hyperbolic = true)
            MipExpressionOpcode.SIGNPOW -> signedPower(first(), second())
            MipExpressionOpcode.CONSTANT, MipExpressionOpcode.VARIABLE ->
                error("nonlinear expression leaf has children")
        }
    }

    @Suppress("ReturnCount")
    private fun power(base: TranscendentalExpression, exponent: TranscendentalExpression): TranscendentalExpression {
        rational(exponent)?.let { return rationalPower(base, it) }
        val fixedBase = rational(base)
        if (fixedBase != null) {
            if (fixedBase.signum() > 0) {
                if (fixedBase == BigFraction.ONE) return ONE
                val logarithm = function(TranscendentalFunction.LOG, base)
                return function(TranscendentalFunction.EXP, product(listOf(exponent, logarithm)))
            }
            if (fixedBase.isZero) {
                domains += relation(exponent, PolynomialRelation.GE, ZERO)
                return TranscendentalExpression.Conditional(functionEquality(exponent, ZERO), ONE, ZERO)
            }
            require(false) { "nonlinear POW requires a nonnegative constant base" }
        }
        require(isProvablyNonnegative(base)) {
            "nonlinear POW with variable exponent requires a nonnegative base"
        }
        val posBase = relation(base, PolynomialRelation.GT, ZERO)
        val zeroBase = functionEquality(base, ZERO)
        val nonnegExp = relation(exponent, PolynomialRelation.GE, ZERO)
        domains += TranscendentalFormula.Or(
            listOf(posBase, TranscendentalFormula.And(listOf(zeroBase, nonnegExp))),
        )
        val safeBase = TranscendentalExpression.Conditional(posBase, base, ONE)
        val logarithm = function(TranscendentalFunction.LOG, safeBase)
        val raised = function(TranscendentalFunction.EXP, product(listOf(exponent, logarithm)))
        val zeroVal = TranscendentalExpression.Conditional(functionEquality(exponent, ZERO), ONE, ZERO)
        return TranscendentalExpression.Conditional(posBase, raised, zeroVal)
    }

    private fun isProvablyNonnegative(expression: TranscendentalExpression): Boolean = when (expression) {
        is TranscendentalExpression.Constant -> expression.value.numerator.signum() >= 0
        is TranscendentalExpression.Variable -> columnLower(expression.id.index)?.let { it.signum() >= 0 } == true
        is TranscendentalExpression.Power -> (expression.exponent and 1) == 0 || isProvablyNonnegative(expression.base)
        is TranscendentalExpression.Sum -> expression.operands.all(::isProvablyNonnegative)
        is TranscendentalExpression.Product -> expression.operands.all(::isProvablyNonnegative)
        else -> false
    }

    private fun rationalPower(base: TranscendentalExpression, exponent: BigFraction): TranscendentalExpression {
        val negative = exponent.signum() < 0
        val integer = exponent.den == BIG_ONE
        if (integer && !negative) return widePower(base, exponent.num)
        if (integer) excludeNearZero(base)
        else domains += relation(base, PolynomialRelation.GE, if (negative) DOMAIN_MARGIN else ZERO)
        val result = auxiliary()
        val basePower = widePower(base, if (negative) -exponent.num else exponent.num)
        val resultPower = widePower(result, exponent.den)
        domains += if (negative) functionEquality(product(listOf(resultPower, basePower)), ONE)
        else functionEquality(resultPower, basePower)
        if (!integer) domains += relation(result, PolynomialRelation.GE, ZERO)
        return result
    }

    private fun logarithm(argument: TranscendentalExpression, opcode: MipExpressionOpcode): TranscendentalExpression {
        domains += relation(argument, PolynomialRelation.GE, DOMAIN_MARGIN)
        val natural = function(TranscendentalFunction.LOG, argument)
        val base = when (opcode) {
            MipExpressionOpcode.LOG2 -> TWO
            MipExpressionOpcode.LOG10 -> functionConstant(BigFraction.ofLong(10L))
            else -> return natural
        }
        return divide(natural, function(TranscendentalFunction.LOG, base))
    }

    private fun sigmoid(argument: TranscendentalExpression, hyperbolic: Boolean): TranscendentalExpression {
        val nonnegative = relation(argument, PolynomialRelation.GE, ZERO)
        val magnitude = TranscendentalExpression.Conditional(nonnegative, argument, negate(argument))
        val scale = if (hyperbolic) TWO else ONE
        val decay = function(TranscendentalFunction.EXP, negate(product(listOf(scale, magnitude))))
        val denominator = sum(listOf(ONE, decay))
        val numerator = if (hyperbolic) sum(listOf(ONE, negate(decay))) else ONE
        val positive = divide(numerator, denominator)
        val negative = if (hyperbolic) negate(positive) else product(listOf(decay, positive))
        return TranscendentalExpression.Conditional(nonnegative, positive, negative)
    }

    private fun signedPower(
        base: TranscendentalExpression,
        exponent: TranscendentalExpression,
    ): TranscendentalExpression {
        domains += relation(exponent, PolynomialRelation.GE, ONE)
        val nonnegative = relation(base, PolynomialRelation.GE, ZERO)
        val isZero = functionEquality(base, ZERO)
        val magnitude = TranscendentalExpression.Conditional(nonnegative, base, negate(base))
        val safe = TranscendentalExpression.Conditional(isZero, ONE, magnitude)
        val logarithm = function(TranscendentalFunction.LOG, safe)
        val positive = function(TranscendentalFunction.EXP, product(listOf(exponent, logarithm)))
        val signed = TranscendentalExpression.Conditional(nonnegative, positive, negate(positive))
        return TranscendentalExpression.Conditional(isZero, ZERO, signed)
    }

    private fun excludeNearZero(divisor: TranscendentalExpression) {
        domains += TranscendentalFormula.Or(listOf(
            relation(divisor, PolynomialRelation.LT, negate(DOMAIN_MARGIN)),
            relation(divisor, PolynomialRelation.GT, DOMAIN_MARGIN),
        ))
    }

    private fun divide(
        numerator: TranscendentalExpression,
        divisor: TranscendentalExpression,
    ): TranscendentalExpression {
        val literal = rational(divisor)
        if (literal != null && !literal.isZero) {
            return product(listOf(numerator, functionConstant(literal.reciprocal())))
        }
        val result = auxiliary()
        domains += functionEquality(product(listOf(divisor, result)), numerator)
        return result
    }
}

private val ZERO = functionConstant(BigFraction.ZERO)
private val ONE = functionConstant(BigFraction.ONE)
private val TWO = functionConstant(BigFraction.ofLong(2L))
private val HALF = BigFraction.ofLong(2L).reciprocal()
private val DOMAIN_MARGIN = functionConstant(mipExpressionDomainMargin)

private fun relation(left: TranscendentalExpression, operation: PolynomialRelation, right: TranscendentalExpression) =
    TranscendentalFormula.Atom(left, operation, right)

private fun function(operation: TranscendentalFunction, argument: TranscendentalExpression) =
    TranscendentalExpression.Function(operation, argument)

private fun rational(value: TranscendentalExpression): BigFraction? = (value as? TranscendentalExpression.Constant)
    ?.value?.let { BigFraction.of(it.numerator, it.denominator) }

private fun negate(value: TranscendentalExpression): TranscendentalExpression =
    product(listOf(functionConstant(BigFraction.MINUS_ONE), value))

private fun sum(values: List<TranscendentalExpression>): TranscendentalExpression {
    val constants = values.mapNotNull(::rational)
    return if (constants.size == values.size) functionConstant(constants.fold(BigFraction.ZERO, BigFraction::plus))
    else TranscendentalExpression.Sum(values)
}

private fun product(values: List<TranscendentalExpression>): TranscendentalExpression {
    val constants = values.mapNotNull(::rational)
    return if (constants.size == values.size) functionConstant(constants.fold(BigFraction.ONE, BigFraction::times))
    else TranscendentalExpression.Product(values)
}
