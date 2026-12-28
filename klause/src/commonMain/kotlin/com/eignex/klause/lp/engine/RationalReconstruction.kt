package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.floor

// A tolerance selects a candidate convergent; only the caller's exact proof check accepts it.
@Suppress("ReturnCount")
internal fun reconstructRational(
    value: Double,
    maxDenominator: Long = LpEngineTuning.DEFAULT.reconstructionMaxDenominator,
    tolerance: Double = RECONSTRUCTION_TOLERANCE,
    maxTerms: Int = LpEngineTuning.DEFAULT.reconstructionMaxTerms,
    onStep: (() -> Unit)? = null,
): Rational? {
    if (!value.isFinite() || maxDenominator < 1L || !tolerance.isFinite() || tolerance < 0.0) return null
    if (abs(value) >= Long.MAX_VALUE.toDouble()) return null
    if (abs(value) < tolerance) return Rational(0L, 1L)
    // The recurrence is carried on the magnitude, so a negative value only signs the numerator.
    val negative = value < 0.0
    val magnitude = abs(value)

    // Convergents pₖ/qₖ from the recurrence pₖ = aₖ·pₖ₋₁ + pₖ₋₂, qₖ = aₖ·qₖ₋₁ + qₖ₋₂.
    var prevNum = 1L
    var prevDen = 0L
    var num = floor(magnitude).toLong()
    var den = 1L
    var rest = magnitude - floor(magnitude)

    repeat(maxTerms) {
        onStep?.invoke()
        if (abs(num.toDouble() / den.toDouble() - magnitude) <= tolerance) {
            return Rational(if (negative) -num else num, den)
        }
        if (rest <= 0.0) return null // the expansion terminated without reaching the tolerance
        val next = 1.0 / rest
        if (!next.isFinite()) return null
        val term = floor(next).toLong()
        rest = next - floor(next)

        // pₖ and qₖ both grow; either overflowing means the value is not a rational this small.
        val nextNum = mulAdd(term, num, prevNum) ?: return null
        val nextDen = mulAdd(term, den, prevDen) ?: return null
        if (nextDen > maxDenominator) return null
        prevNum = num
        prevDen = den
        num = nextNum
        den = nextDen
    }
    return null
}

// Null when a·b + c leaves Long.
private fun mulAdd(a: Long, b: Long, c: Long): Long? {
    val acc = Int128()
    acc.addProduct(a, b)
    acc.addProduct(c, 1L)
    return if (acc.fitsLong()) acc.toLong() else null
}

// The result is exactly L·values for a positive integer L, the least common denominator. A ray is defined only up
// to positive scale, so clearing denominators loses nothing and lets the certificate be checked in integers. Null
// when an entry is not a small rational or the denominator or a scaled entry escapes Long.
@Suppress("ReturnCount")
internal fun reconstructIntegerVector(
    values: DoubleArray,
    maxDenominator: Long = LpEngineTuning.DEFAULT.reconstructionMaxDenominator,
    tolerance: Double = RECONSTRUCTION_TOLERANCE,
    maxTerms: Int = LpEngineTuning.DEFAULT.reconstructionMaxTerms,
): LongArray? {
    val parts = arrayOfNulls<Rational>(values.size)
    var common = 1L
    for (i in values.indices) {
        val r = reconstructRational(values[i], maxDenominator, tolerance, maxTerms) ?: return null
        parts[i] = r
        common = lcm(common, r.denominator) ?: return null
        if (common > maxDenominator) return null
    }
    val out = LongArray(values.size)
    for (i in values.indices) {
        val r = parts[i] ?: return null
        val scaled = Int128()
        scaled.addProduct(r.numerator, common / r.denominator)
        if (!scaled.fitsLong()) return null
        out[i] = scaled.toLong()
    }
    return out
}

// Both arguments positive; null on overflow.
private fun lcm(a: Long, b: Long): Long? {
    val g = gcdMagnitude(a, b).toLong()
    val acc = Int128()
    acc.addProduct(a / g, b)
    return if (acc.fitsLong()) acc.toLong() else null
}

// Denominator bound for rational reconstruction of a refined iterate, following Gleixner, Steffy and Wolter,
// "Iterative Refinement for Linear Programming", INFORMS J. Comput. 28(3), 2016,
// https://doi.org/10.1287/ijoc.2016.0692.
internal fun reconstructionDenominator(
    violation: BigFraction,
    correction: BigFraction,
    meter: ReconstructionMeter,
    floor: BigInt = LpEngineTuning.DEFAULT.reconstructionFloor,
): BigInt {
    require(violation.signum() > 0 && correction.signum() > 0)
    val product = meter.fraction(violation * correction)
    val square = meter.integer(product.den / product.num)
    if (square <= BIG_ONE) return floor
    var root = meter.integer(BIG_ONE shl ((square.magnitudeBitLength() + 1) / 2))
    while (true) {
        val next = meter.integer((root + square / root) shr 1)
        if (next >= root) return maxOf(floor, root)
        root = next
    }
}

// 30-bit fixed-point mantissa of sqrt(10/11), preserving the 11/10 per-round correction growth without
// forming multi-thousand-bit BigFraction powers. Products stay within 60 bits of signed Long.
private const val DENOMINATOR_DECAY_SHIFT: Int = 30
private const val DENOMINATOR_DECAY_UNIT: Long = 1L shl DENOMINATOR_DECAY_SHIFT
private const val DENOMINATOR_DECAY_HALF: Long = 1L shl (DENOMINATOR_DECAY_SHIFT - 1)
private const val DENOMINATOR_DECAY_MANTISSA: Long = 1_023_772_306L

internal fun nextReconstructionRound(round: Int): Int = (round.toLong() * 6L / 5L + 1L)
    .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()

private fun normalizeFixedDecay(product: Long): Long =
    if (product < DENOMINATOR_DECAY_HALF) product shl 1 else product

// Decays a denominator bound by (10/11)^(steps / 2) in O(log steps) fixed-point arithmetic, clamped at floor.
internal fun decayReconstructionDenominator(
    denominator: BigInt,
    steps: Int,
    meter: ReconstructionMeter,
    floor: BigInt = LpEngineTuning.DEFAULT.reconstructionFloor,
): BigInt {
    require(denominator.signum() > 0 && steps >= 0)
    if (steps == 0 || denominator <= floor) return maxOf(floor, denominator)
    val bitLimit = denominator.magnitudeBitLength().toLong()
    var resMantissa = DENOMINATOR_DECAY_UNIT
    var resShift = 0L
    var baseMantissa = DENOMINATOR_DECAY_MANTISSA
    var baseShift = 0L
    var remaining = steps
    while (remaining > 0 && resShift < bitLimit) {
        meter.step()
        if ((remaining and 1) != 0) {
            val raw = (resMantissa * baseMantissa) ushr DENOMINATOR_DECAY_SHIFT
            resShift += baseShift + if (raw < DENOMINATOR_DECAY_HALF) 1L else 0L
            resMantissa = normalizeFixedDecay(raw)
        }
        remaining = remaining ushr 1
        if (remaining > 0 && resShift < bitLimit) {
            val raw = (baseMantissa * baseMantissa) ushr DENOMINATOR_DECAY_SHIFT
            baseShift += baseShift + if (raw < DENOMINATOR_DECAY_HALF) 1L else 0L
            baseMantissa = normalizeFixedDecay(raw)
            if (baseShift >= bitLimit) resShift = bitLimit
        }
    }
    return if (resShift >= bitLimit) {
        floor
    } else {
        val shifted = meter.integer(denominator shr resShift.toInt())
        if (shifted <= floor) {
            floor
        } else {
            maxOf(floor, meter.integer((shifted * bigIntOf(resMantissa)) shr DENOMINATOR_DECAY_SHIFT))
        }
    }
}

internal fun reconstructExactVector(
    values: List<BigFraction>,
    denominator: BigInt,
    meter: ReconstructionMeter,
): List<BigFraction>? {
    require(denominator.signum() > 0)
    meter.phase = ReconstructionPhase.VECTOR
    return try {
        reconstructLongVector(values, denominator, meter)
    } catch (_: ReconstructionOverflow) {
        meter.vectorRestarts++
        reconstructBigVector(values, denominator, meter)
    }
}

@Suppress("ThrowsCount")
private fun reconstructLongVector(
    values: List<BigFraction>,
    denominator: BigInt,
    meter: ReconstructionMeter,
): List<BigFraction>? {
    if (denominator.magnitudeBitLength() > 63) throw ReconstructionOverflow()
    val limit = denominator.toLongExact()
    meter.storage(values.size.toLong() * 16L)
    val parts = ArrayList<BigFraction>(values.size)
    var common = 1L
    for (value in values) {
        meter.fraction(value)
        if (value.maxBitLength() > 63) throw ReconstructionOverflow()
        val rawNum = value.numeratorLongOrNull() ?: throw ReconstructionOverflow()
        var n = if (rawNum < 0L) -rawNum else rawNum
        var d = value.denominatorLongOrNull() ?: throw ReconstructionOverflow()
        var p0 = 0L
        var p1 = 1L
        var q0 = 1L
        var q1 = 0L
        while (d != 0L) {
            meter.step()
            val a = n / d
            val p = mulAdd(a, p1, p0) ?: throw ReconstructionOverflow()
            val q = mulAdd(a, q1, q0) ?: throw ReconstructionOverflow()
            if (q > limit) break
            p0 = p1
            p1 = p
            q0 = q1
            q1 = q
            val rest = n % d
            n = d
            d = rest
        }
        common = lcm(common, q1) ?: throw ReconstructionOverflow()
        if (common > limit) {
            meter.vectorRejection = ReconstructionVectorRejection(meter.integer(bigIntOf(common)), denominator)
            return null
        }
        parts += meter.fraction(
            BigFraction.of(if (value.signum() < 0) -p1 else p1, q1),
        )
    }
    return parts.toList()
}

private fun lcm(a: BigInt, b: BigInt): BigInt = when {
    b == BIG_ONE || a == b -> a
    a == BIG_ONE -> b
    else -> a / a.gcd(b) * b
}

private fun reconstructBigVector(
    values: List<BigFraction>,
    denominator: BigInt,
    meter: ReconstructionMeter,
): List<BigFraction>? {
    meter.integer(denominator)
    meter.storage(values.size.toLong() * 16L)
    val parts = ArrayList<BigFraction>(values.size)
    var common = BIG_ONE
    for (value in values) {
        meter.fraction(value)
        val magnitude = value.num.abs()
        var n = magnitude
        var d = value.den
        var p0 = BIG_ZERO
        var p1 = BIG_ONE
        var q0 = BIG_ONE
        var q1 = BIG_ZERO
        while (!d.isZero()) {
            // A reduced input ends at divisor one. Its final convergent is the input itself.
            val last = d == BIG_ONE
            val a = meter.integer(if (last) n else n / d)
            val p = meter.integer(if (last) magnitude else a * p1 + p0)
            val q = meter.integer(if (last) value.den else a * q1 + q0)
            if (q > denominator) break
            p0 = p1
            p1 = p
            q0 = q1
            q1 = q
            val rest = meter.integer(if (last) BIG_ZERO else n.remainderOf(d))
            n = d
            d = rest
        }
        common = meter.integer(lcm(common, q1))
        if (common > denominator) {
            meter.vectorRejection = ReconstructionVectorRejection(common, denominator)
            return null
        }
        val part = if (d.isZero()) value else BigFraction.of(if (value.signum() < 0) -p1 else p1, q1)
        parts += meter.fraction(part)
    }
    return parts.toList()
}
