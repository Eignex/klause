package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

internal fun SourcePolynomialFunction.valueBounds(
    values: List<BigFraction>,
    stop: ExecutionControl,
    decided: ((RationalInterval) -> Boolean)? = null,
): RationalInterval? {
    val argument = input?.let(values::get) ?: BigFraction.ZERO
    val binary = if (decided != null) {
        evaluateBinary(argument, stop)?.also { if (decided(it)) return it }
    } else null
    if (stop()) return null
    val exact = evaluateExact(argument, stop)
    if (exact != null) return RationalInterval(exact, exact)
    if (stop()) return null
    if (decided == null) return evaluateBinary(argument, stop)
    return refineOutwardBounds(argument, stop, decided) ?: binary
}

internal fun exactWitnessPower(base: BigFraction, degree: BigInt, stop: ExecutionControl): BigFraction? {
    if (degree.isZero()) return BigFraction.ONE
    if (base.isZero || base == BigFraction.ONE) return base
    // Both sides of a reduced fraction stay coprime under powers; reject degrees whose exact result cannot fit Int bits.
    val minimumBits = base.maxBitLength() - 1
    if (minimumBits > 0 && degree > bigIntOf((Int.MAX_VALUE.toLong() - 1L) / minimumBits)) return null
    return power(base, degree, BigFraction.ONE, stop) { left, right ->
        if (boundedWitnessOperands(left, right, stop)) left * right else null
    }
}

private fun boundedWitnessOperands(left: BigFraction, right: BigFraction, stop: ExecutionControl): Boolean {
    val width = left.width() + right.width()
    return !stop.stoppedAfter(width) && width <= Int.MAX_VALUE
}

internal fun SourcePolynomialFunction.permitsRecession(
    values: List<BigFraction>,
    direction: List<BigFraction>,
    tolerance: SourceTolerance?,
    stop: ExecutionControl,
): Boolean {
    if (stop.stoppedAfter(coefficients.size.toLong())) return false
    val base = input
    val baseStep = if (base == null) BigFraction.ZERO else direction[base]
    if (!baseStep.isZero && coefficients.any { (degree, coefficient) ->
            degree != BIG_ZERO && degree != BIG_ONE && !coefficient.isZero
        }
    ) return false
    val argument = base?.let(values::get) ?: BigFraction.ZERO
    val expected = evaluateExact(argument, stop) ?: return false
    val expectedStep = (coefficients[BIG_ONE] ?: BigFraction.ZERO) * baseStep
    val absolute = tolerance?.absolute?.let { BigFraction.of(it.numerator, it.denominator) } ?: BigFraction.ZERO
    val relative = tolerance?.relative?.let { BigFraction.of(it.numerator, it.denominator) } ?: BigFraction.ZERO
    return LinearRayValue(values[result], direction[result])
        .withinValueBand(LinearRayValue(expected, expectedStep), absolute, relative)
}

private fun SourcePolynomialFunction.evaluateExact(argument: BigFraction, stop: ExecutionControl): BigFraction? {
    var sum = BigFraction.ZERO
    for ((degree, coefficient) in coefficients) {
        if (stop.stoppedAfter()) return null
        if (coefficient.isZero) continue
        val powered = exactWitnessPower(argument, degree, stop) ?: return null
        if (!boundedWitnessOperands(coefficient, powered, stop)) return null
        val term = coefficient * powered
        if (!boundedWitnessOperands(sum, term, stop)) return null
        sum += term
    }
    return sum
}

private fun SourcePolynomialFunction.evaluateBinary(
    argument: BigFraction,
    stop: ExecutionControl,
): RationalInterval? {
    val binary = evaluate(argument.outwardInterval() ?: return null, FLOAT_ZERO, FLOAT_ONE, stop,
        BigFraction::outwardInterval, FloatInterval::outwardSum, FloatInterval::outwardProduct) ?: return null
    return RationalInterval(requireNotNull(BigFraction.ofDouble(binary.lo)),
        requireNotNull(BigFraction.ofDouble(binary.hi)))
}

private fun SourcePolynomialFunction.refineOutwardBounds(
    argument: BigFraction,
    stop: ExecutionControl,
    decided: (RationalInterval) -> Boolean,
): RationalInterval? {
    val arithmetic = TranscendentalArithmetic(stop)
    var last: RationalInterval? = null
    var terms = SOURCE_ENCLOSURE_INITIAL_TERMS
    return try {
        while (true) {
            val precision = 3L * terms + 20L
            val enclosed = evaluate(
                RationalEnclosure.point(argument),
                RationalEnclosure.point(BigFraction.ZERO),
                RationalEnclosure.point(BigFraction.ONE),
                stop,
                scalar = { RationalEnclosure.point(it) },
                add = { a, b -> arithmetic.add(a, b).outwardRound(precision, arithmetic) },
                multiply = { a, b -> arithmetic.multiply(a, b).outwardRound(precision, arithmetic) },
            ) ?: return null
            val interval = RationalInterval(enclosed.lower, enclosed.upper)
            last = interval
            if (decided(interval) || terms > ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2) return interval
            terms *= 2
        }
        @Suppress("UNREACHABLE_CODE")
        last
    } catch (_: TranscendentalInterrupted) {
        null
    } catch (_: TranscendentalResourceLimit) {
        last
    }
}

private fun RationalEnclosure.outwardRound(
    precision: Long,
    arithmetic: TranscendentalArithmetic,
): RationalEnclosure {
    fun round(value: BigFraction, upper: Boolean): BigFraction {
        val numBits = value.numeratorBitLength()
        val denBits = value.denominatorBitLength()
        if (value.isZero || denBits <= precision) return value
        val shift = precision + denBits - numBits
        val grid = arithmetic.dyadicGrid(shift)
        val scaled = arithmetic.multiply(value, grid)
        val rounded = if (upper) scaled.ceil() else scaled.floor()
        return arithmetic.divide(rounded, grid)
    }
    return RationalEnclosure(round(lower, upper = false), round(upper, upper = true))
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
        if (stop.stoppedAfter()) return null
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
        if (stop.stoppedAfter()) return null
        if ((exponent.toLong() and 1L) != 0L) value = multiply(value, power) ?: return null
        exponent = exponent shr 1
        if (!exponent.isZero()) power = multiply(power, power) ?: return null
    }
    return value
}

private fun BigFraction.width(): Long = numeratorBitLength().toLong() + denominatorBitLength()

private val FLOAT_ZERO = FloatInterval(0.0, 0.0)
private val FLOAT_ONE = FloatInterval(1.0, 1.0)
