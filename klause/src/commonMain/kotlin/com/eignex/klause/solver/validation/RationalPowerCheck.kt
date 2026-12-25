package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.times

internal sealed interface RationalPowerCheck {
    class Accepted(val violation: BigFraction) : RationalPowerCheck
    data object Rejected : RationalPowerCheck
}

internal fun SourceRationalPower.checkValue(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stop: ExecutionControl,
): RationalPowerCheck? {
    val base = values[input]
    if (base.signum() < 0 || (base.isZero && exponent.signum() < 0)) return RationalPowerCheck.Rejected
    val reported = values[result]
    val comparison = PowerEndpointComparison(base, exponent, stop)
    val side = comparison.compare(reported)
    if (side == 0) return RationalPowerCheck.Accepted(BigFraction.ZERO)

    val withinAbsolute = if (absolute.isZero) side?.let { false }
    else comparison.inBand(reported - absolute, reported + absolute)
    if (withinAbsolute == true) return RationalPowerCheck.Accepted(absolute)
    if (relative >= BigFraction.ONE) {
        val bound = if (side == -1) reported else comparison.magnitudeUpper(reported.magnitude()) ?: return null
        val violation = if (side == -1) bound else larger(reported.magnitude(), bound - reported)
        return RationalPowerCheck.Accepted(violation)
    }
    if (relative.isZero || reported.signum() < 0) {
        return if (withinAbsolute == false) RationalPowerCheck.Rejected else null
    }

    val plus = BigFraction.ONE + relative
    val minus = BigFraction.ONE - relative
    val lower = reported * minus * plus.reciprocal()
    val upper = reported * plus * minus.reciprocal()
    return when (comparison.inBand(lower, upper)) {
        true -> RationalPowerCheck.Accepted(when (side) {
            -1 -> reported - lower
            1 -> upper - reported
            else -> larger(reported - lower, upper - reported)
        })
        false -> if (withinAbsolute == false) RationalPowerCheck.Rejected else null
        null -> null
    }
}

internal fun SourceRationalPower.permitsRecession(
    values: List<BigFraction>,
    direction: List<BigFraction>,
    tolerance: SourceTolerance?,
    stop: ExecutionControl,
): Boolean {
    if (stop() || direction[input].signum() < 0) return false
    if (tolerance != null && tolerance.relative >= SemanticRational.ONE) return true
    if (!direction[result].isZero) return false
    if (direction[input].isZero) return true
    // A reciprocal power along an increasing base tends to zero. The result band is an interval.
    val absolute = tolerance?.absolute?.let { BigFraction.of(it.numerator, it.denominator) } ?: BigFraction.ZERO
    return exponent.signum() < 0 && values[result].magnitude() <= absolute
}

private class PowerEndpointComparison(
    private val base: BigFraction,
    private val exponent: BigFraction,
    private val stop: ExecutionControl,
) {
    private val argument: BigFraction by lazy {
        if (exponent.signum() < 0) base.reciprocal() else base
    }
    private val numeratorDegree: BigInt by lazy {
        if (exponent.signum() < 0) exponent.negated().num else exponent.num
    }
    private val basePower by lazy { exactWitnessPower(argument, numeratorDegree, stop) }
    private val arithmetic = TranscendentalArithmetic(stop)
    private val logarithms = HashMap<Int, RationalEnclosure>()

    // Raising both sides to the positive denominator preserves order on nonnegative endpoints.
    fun compare(endpoint: BigFraction): Int? {
        if (stop()) return null
        if (base.isZero) return BigFraction.ZERO.compareTo(endpoint).compareTo(0)
        if (endpoint.signum() <= 0) return 1
        if (base == BigFraction.ONE) return BigFraction.ONE.compareTo(endpoint).compareTo(0)
        if (endpoint == BigFraction.ONE) return base.compareTo(endpoint).compareTo(0) * exponent.signum()
        val quick = compareBitBounds(argument, numeratorDegree, endpoint, exponent.den)
        if (quick != 0) return quick
        if (canEqualPower(argument, numeratorDegree, endpoint, exponent.den)) {
            val poweredBase = basePower
            if (poweredBase != null) {
                val poweredEndpoint = exactWitnessPower(endpoint, exponent.den, stop)
                if (poweredEndpoint != null) return poweredBase.compareTo(poweredEndpoint).compareTo(0)
            }
            if (stop()) return null
        }
        return compareLogarithms(endpoint)
    }

    fun inBand(lower: BigFraction, upper: BigFraction): Boolean? {
        val low = compare(lower)
        if (low == -1) return false
        val high = compare(upper)
        if (high == 1) return false
        return if (low == null || high == null) null else true
    }

    fun magnitudeUpper(reportedMagnitude: BigFraction): BigFraction? {
        var bound = larger(BigFraction.ofLong(2L), reportedMagnitude)
        while (true) {
            if (stop()) return null
            val order = compare(bound)
            if (order != null && order <= 0) return bound
            val width = bound.numeratorBitLength().toLong() + bound.denominatorBitLength()
            if (stop.stoppedAfter(width) || width > Int.MAX_VALUE / 2) return null
            bound *= bound
        }
    }

    // Compare the scaled logs when the exact powers cannot be equal or would overflow Int bit-lengths.
    private fun compareLogarithms(endpoint: BigFraction): Int? {
        return try {
            var terms = RATIONAL_POWER_INITIAL_TERMS
            while (true) {
                stop.charge(terms.toLong())
                if (stop()) break
                val logPower = logarithms.getOrPut(terms) {
                    arithmetic.multiply(arithmetic.log(RationalEnclosure.point(base), terms),
                        RationalEnclosure.point(exponent))
                }
                val logEndpoint = arithmetic.log(RationalEnclosure.point(endpoint), terms)
                if (logPower.upper < logEndpoint.lower) return -1
                if (logPower.lower > logEndpoint.upper) return 1
                if (terms > ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2) break
                terms *= 2
            }
            null
        } catch (_: TranscendentalInterrupted) {
            null
        } catch (_: TranscendentalResourceLimit) {
            null
        }
    }
}

internal fun exactPowerEquals(
    base: BigFraction,
    exponent: BigFraction,
    target: BigFraction,
    stop: ExecutionControl,
): Boolean? {
    if (stop()) return null
    if (exponent.isZero) return target == BigFraction.ONE
    if (target == BigFraction.ONE) return false
    val argument = if (exponent.signum() < 0) base.reciprocal() else base
    val p = if (exponent.signum() < 0) exponent.negated().num else exponent.num
    val q = exponent.den
    if (compareBitBounds(argument, p, target, q) != 0 || !canEqualPower(argument, p, target, q)) return false
    val left = exactWitnessPower(argument, p, stop) ?: return null
    val right = exactWitnessPower(target, q, stop) ?: return null
    return left == right
}

// 2^lo <= x <= 2^hi for every positive reduced fraction x, so non-overlapping scaled bounds decide order in O(1).
private fun compareBitBounds(argument: BigFraction, p: BigInt, endpoint: BigFraction, q: BigInt): Int {
    val argLo = log2Lower(argument)
    val argHi = log2Upper(argument)
    val endLo = log2Lower(endpoint)
    val endHi = log2Upper(endpoint)
    if (p * argLo > q * endHi) return 1
    if (p * argHi < q * endLo) return -1
    return 0
}

private fun log2Lower(value: BigFraction): BigInt = bigIntOf(
    if (value.den == BIG_ONE) value.numeratorBitLength().toLong() - 1L
    else value.numeratorBitLength().toLong() - value.denominatorBitLength() - 1L,
)

private fun log2Upper(value: BigFraction): BigInt = bigIntOf(
    if (value.num == BIG_ONE) 1L - value.denominatorBitLength().toLong()
    else value.numeratorBitLength().toLong() - value.denominatorBitLength() + 1L,
)

// For reduced positive fractions with gcd(p, q) = 1, argument^p = endpoint^q implies argument is a q-th power and
// endpoint is a p-th power, bounding both exponents by the opposite side's bit length.
private fun canEqualPower(argument: BigFraction, p: BigInt, endpoint: BigFraction, q: BigInt): Boolean {
    if ((argument.num == BIG_ONE) != (endpoint.num == BIG_ONE)) return false
    if ((argument.den == BIG_ONE) != (endpoint.den == BIG_ONE)) return false
    if (argument.num > BIG_ONE &&
        (bigIntOf(argument.numeratorBitLength().toLong() - 1L) < q ||
            bigIntOf(endpoint.numeratorBitLength().toLong() - 1L) < p)
    ) return false
    if (argument.den > BIG_ONE &&
        (bigIntOf(argument.denominatorBitLength().toLong() - 1L) < q ||
            bigIntOf(endpoint.denominatorBitLength().toLong() - 1L) < p)
    ) return false
    return true
}

private fun larger(left: BigFraction, right: BigFraction): BigFraction = if (left > right) left else right
