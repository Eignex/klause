package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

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
    private val basePower by lazy {
        val magnitude = if (exponent.signum() < 0) exponent.negated() else exponent
        val argument = if (exponent.signum() < 0) base.reciprocal() else base
        exactWitnessPower(argument, magnitude.num, stop)
    }
    private val arithmetic = TranscendentalArithmetic(stop, maximumWork = 100_000L)
    private val logarithms = HashMap<Int, RationalEnclosure>()

    // Raising both sides to the positive denominator preserves order on nonnegative endpoints.
    fun compare(endpoint: BigFraction): Int? {
        if (stop()) return null
        if (base.isZero) return BigFraction.ZERO.compareTo(endpoint).compareTo(0)
        if (endpoint.signum() <= 0) return 1
        if (base == BigFraction.ONE) return BigFraction.ONE.compareTo(endpoint).compareTo(0)
        if (endpoint == BigFraction.ONE) return base.compareTo(endpoint).compareTo(0) * exponent.signum()
        val poweredBase = basePower
        if (poweredBase != null) {
            val poweredEndpoint = exactWitnessPower(endpoint, exponent.den, stop)
            if (poweredEndpoint != null) return poweredBase.compareTo(poweredEndpoint).compareTo(0)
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
        basePower?.let { return larger(BigFraction.ONE, it) }
        var bound = larger(BigFraction.ofLong(2L), reportedMagnitude)
        while (maxOf(bound.num.magnitudeBitLength(), bound.den.magnitudeBitLength()) <= EXACT_WITNESS_POWER_BITS / 2L) {
            if (stop()) return null
            val order = compare(bound)
            if (order != null && order <= 0) return bound
            stop.charge(bound.num.magnitudeBitLength().toLong() + bound.den.magnitudeBitLength())
            bound *= bound
        }
        return null
    }

    // Compare the scaled logs when the exact powers would require oversized integers.
    private fun compareLogarithms(endpoint: BigFraction): Int? {
        return try {
            var terms = 8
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

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun larger(left: BigFraction, right: BigFraction): BigFraction = if (left > right) left else right
