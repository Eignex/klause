package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong
import kotlin.math.nextDown
import kotlin.math.nextUp

internal fun SourcePolynomialFunction.valueBounds(
    values: List<BigFraction>,
    stop: ExecutionControl,
): RationalInterval? {
    val argument = input?.let(values::get) ?: BigFraction.ZERO
    val exact = evaluate(argument, BigFraction.ZERO, BigFraction.ONE, stop, { it },
        add = { a, b -> if (boundedWitnessOperands(a, b, stop)) a + b else null },
        multiply = { a, b -> if (boundedWitnessOperands(a, b, stop)) a * b else null })
    if (exact != null) return RationalInterval(exact, exact)
    if (stop()) return null
    val binary = evaluate(argument.outwardInterval() ?: return null, FLOAT_ZERO, FLOAT_ONE, stop,
        BigFraction::outwardInterval, FloatInterval::outwardSum, FloatInterval::outwardProduct) ?: return null
    return RationalInterval(requireNotNull(BigFraction.ofDouble(binary.lo)),
        requireNotNull(BigFraction.ofDouble(binary.hi)))
}

internal fun exactWitnessPower(base: BigFraction, degree: BigInt, stop: ExecutionControl): BigFraction? {
    if (degree.isZero()) return BigFraction.ONE
    if (base.isZero || base == BigFraction.ONE) return base
    // Both sides of a reduced fraction stay coprime under powers.
    val minimumBits = maxOf(base.num.magnitudeBitLength(), base.den.magnitudeBitLength()) - 1
    if (minimumBits > 0 && degree > bigIntOf((EXACT_WITNESS_POWER_BITS - 1) / minimumBits)) return null
    return power(base, degree, BigFraction.ONE, stop) { left, right ->
        if (boundedWitnessOperands(left, right, stop)) left * right else null
    }
}

private fun boundedWitnessOperands(left: BigFraction, right: BigFraction, stop: ExecutionControl): Boolean {
    val width = left.width() + right.width()
    stop.charge(width)
    return width <= EXACT_WITNESS_POWER_BITS && !stop()
}

internal fun SourcePolynomialFunction.permitsRecession(
    values: List<BigFraction>,
    direction: List<BigFraction>,
    tolerance: SourceTolerance?,
    stop: ExecutionControl,
): Boolean {
    stop.charge(coefficients.size.toLong())
    if (stop()) return false
    val base = input
    val baseStep = if (base == null) BigFraction.ZERO else direction[base]
    if (!baseStep.isZero && coefficients.any { (degree, coefficient) ->
            degree != BIG_ZERO && degree != BIG_ONE && !coefficient.isZero
        }
    ) return false
    val expected = valueBounds(values, stop)?.takeIf { it.isPoint }?.lower ?: return false
    val expectedStep = (coefficients[BIG_ONE] ?: BigFraction.ZERO) * baseStep
    val absolute = tolerance?.absolute?.let { BigFraction.of(it.numerator, it.denominator) } ?: BigFraction.ZERO
    val relative = tolerance?.relative?.let { BigFraction.of(it.numerator, it.denominator) } ?: BigFraction.ZERO
    return LinearRayValue(values[result], direction[result])
        .withinValueBand(LinearRayValue(expected, expectedStep), absolute, relative)
}

private inline fun <T> SourcePolynomialFunction.evaluate(
    base: T,
    zero: T,
    one: T,
    stop: ExecutionControl,
    scalar: (BigFraction) -> T?,
    add: (T, T) -> T?,
    multiply: (T, T) -> T?,
): T? {
    var sum = zero
    for ((degree, coefficient) in coefficients) {
        stop.charge(1L)
        if (stop()) return null
        if (coefficient.isZero) continue
        val scale = scalar(coefficient) ?: return null
        val power = power(base, degree, one, stop, multiply) ?: return null
        val term = multiply(scale, power) ?: return null
        sum = add(sum, term) ?: return null
    }
    return sum
}

private inline fun <T> power(
    base: T,
    degree: BigInt,
    one: T,
    stop: ExecutionControl,
    multiply: (T, T) -> T?,
): T? {
    var exponent = degree
    var power = base
    var value = one
    while (!exponent.isZero()) {
        stop.charge(1L)
        if (stop()) return null
        if ((exponent.toLong() and 1L) != 0L) value = multiply(value, power) ?: return null
        exponent = exponent shr 1
        if (!exponent.isZero()) power = multiply(power, power) ?: return null
    }
    return value
}

private fun BigFraction.width(): Long = num.magnitudeBitLength().toLong() + den.magnitudeBitLength()

private fun FloatInterval.outwardSum(other: FloatInterval): FloatInterval? = when {
    this == FLOAT_ZERO -> other
    other == FLOAT_ZERO -> this
    else -> finiteFloatInterval((lo + other.lo).nextDown(), (hi + other.hi).nextUp())
}

private val FLOAT_ZERO = FloatInterval(0.0, 0.0)
private val FLOAT_ONE = FloatInterval(1.0, 1.0)
