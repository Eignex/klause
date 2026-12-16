package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.narrowToNearestDoubles
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.real.ExactRealExpression
import com.eignex.klause.arithmetic.real.ExactRealFunction
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class CheckedSymbolicObjective(val value: ExactRealValue, val bounds: RationalEnclosure)

private const val SOURCE_ENCLOSURE_TERMS = 128

internal class GraphSourceArithmetic(private val stop: ExecutionControl) {
    private val algebraic = AlgebraicArithmetic(PolynomialArithmetic(stop))
    private val symbolic by lazy(LazyThreadSafetyMode.NONE) {
        ExactRealArithmetic(
            TranscendentalArithmetic(stop, compactArctangentEnclosure = true),
            algebraic,
            maximumComparisonTerms = SOURCE_ENCLOSURE_TERMS,
            compactExponentialSquaring = true,
        )
    }

    fun rational(value: BigFraction): ExactRealValue = scalar(algebraic.rational(value))

    fun scalar(value: AlgebraicReal): ExactRealValue = ExactRealValue(ExactRealExpression.Algebraic(value))

    fun add(left: ExactRealValue, right: ExactRealValue): ExactRealValue =
        binary(left, right, algebraic::add) { symbolic.add(listOf(left, right)) }

    fun subtract(left: ExactRealValue, right: ExactRealValue): ExactRealValue =
        binary(left, right, algebraic::subtract) { symbolic.add(listOf(left, negate(right))) }

    fun multiply(left: ExactRealValue, right: ExactRealValue): ExactRealValue =
        binary(left, right, algebraic::multiply) { symbolic.multiply(listOf(left, right)) }

    fun negate(value: ExactRealValue): ExactRealValue =
        value.algebraic?.let { scalar(algebraic.negate(it)) } ?: symbolic.negate(value)

    fun compare(left: ExactRealValue, right: ExactRealValue): Int {
        val first = left.algebraic
        val second = right.algebraic
        return if (first != null && second != null) algebraic.compare(first, second)
        else symbolic.compare(left, right) ?: throw RealCertificationUnavailable()
    }

    fun compareOrNull(left: ExactRealValue, right: ExactRealValue): Int? = try {
        compare(left, right)
    } catch (_: RealCertificationUnavailable) {
        null
    } catch (_: TranscendentalResourceLimit) {
        null
    }

    fun sign(value: ExactRealValue): Int =
        value.algebraic?.let(algebraic::sign) ?: compare(value, rational(BigFraction.ZERO))

    fun exponential(argument: ExactRealValue): ExactRealValue = symbolic.function(ExactRealFunction.EXP, argument)

    fun logarithm(argument: ExactRealValue): ExactRealValue = symbolic.function(ExactRealFunction.LOG, argument)

    fun circular(function: CircularFunction, argument: ExactRealValue): ExactRealValue = when (function) {
        CircularFunction.SIN -> symbolic.function(ExactRealFunction.SIN, argument)
        CircularFunction.COS -> symbolic.function(ExactRealFunction.COS, argument)
        CircularFunction.ASIN -> symbolic.function(ExactRealFunction.ASIN, argument)
        CircularFunction.ACOS -> symbolic.function(ExactRealFunction.ACOS, argument)
        CircularFunction.ATAN -> symbolic.function(ExactRealFunction.ATAN, argument)
        CircularFunction.TAN -> {
            val cosine = symbolic.function(ExactRealFunction.COS, argument)
            if (sign(cosine) == 0) throw RealDomainInvalid()
            multiply(symbolic.function(ExactRealFunction.SIN, argument), reciprocal(cosine))
        }
    }

    fun atan2(
        ordinate: ExactRealValue,
        abscissa: ExactRealValue,
        negativeZeroOrdinate: () -> Boolean,
        negativeZeroAbscissa: () -> Boolean,
    ): ExactRealValue {
        val ySign = sign(ordinate)
        val xSign = sign(abscissa)
        val pi by lazy(LazyThreadSafetyMode.NONE) { symbolic.pi() }
        val halfPi by lazy(LazyThreadSafetyMode.NONE) { multiply(rational(BigFraction.ofLong(2).reciprocal()), pi) }
        if (ySign == 0) {
            val negativeX = xSign < 0 || (xSign == 0 && negativeZeroAbscissa())
            if (!negativeX) return rational(BigFraction.ZERO)
            return if (negativeZeroOrdinate()) negate(pi) else pi
        }
        if (xSign == 0) return if (ySign < 0) negate(halfPi) else halfPi
        val y = if (ySign < 0) negate(ordinate) else ordinate
        val x = if (xSign < 0) negate(abscissa) else abscissa
        val steep = (compareOrNull(y, x) ?: 0) > 0
        val ratio = if (steep) multiply(x, reciprocal(y)) else multiply(y, reciprocal(x))
        val principal = circular(CircularFunction.ATAN, ratio)
        val acute = if (steep) subtract(halfPi, principal) else principal
        val angle = if (xSign < 0) subtract(pi, acute) else acute
        return if (ySign < 0) negate(angle) else angle
    }

    fun principalRoot(value: ExactRealValue): ExactRealValue? {
        val algebraicValue = value.algebraic
        if (algebraicValue != null) return algebraic.principalRoot(algebraicValue)?.let(::scalar)
        val sign = sign(value)
        if (sign < 0) return null
        if (sign == 0) return rational(BigFraction.ZERO)
        val logarithm = symbolic.function(ExactRealFunction.LOG, value)
        return exponential(multiply(rational(BigFraction.ofLong(2).reciprocal()), logarithm))
    }

    fun reciprocal(value: ExactRealValue): ExactRealValue {
        value.algebraic?.let { return scalar(algebraic.reciprocal(it)) }
        val negative = sign(value) < 0
        val logarithm = symbolic.function(ExactRealFunction.LOG, if (negative) negate(value) else value)
        val inverse = exponential(negate(logarithm))
        return if (negative) negate(inverse) else inverse
    }

    fun narrow(value: ExactRealValue): AlgebraicReal? =
        value.algebraic?.let { narrowToNearestDoubles(listOf(it), stop).single() }

    fun bounds(value: ExactRealValue): RationalEnclosure {
        value.algebraic?.let { return RationalEnclosure(it.lowerBound, it.upperBound) }
        var terms = 16
        while (true) {
            try {
                return symbolic.enclose(value, terms)
            } catch (failure: RealCertificationUnavailable) {
                if (terms == SOURCE_ENCLOSURE_TERMS) throw failure
                terms *= 2
            } catch (_: TranscendentalResourceLimit) {
                throw RealCertificationUnavailable()
            }
        }
    }

    private inline fun binary(
        left: ExactRealValue,
        right: ExactRealValue,
        operation: (AlgebraicReal, AlgebraicReal) -> AlgebraicReal,
        symbolicOperation: () -> ExactRealValue,
    ): ExactRealValue {
        val first = left.algebraic
        val second = right.algebraic
        return if (first != null && second != null) scalar(operation(first, second)) else symbolicOperation()
    }
}
