package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round

internal val halfPiBounds = FloatInterval(1.5707963267948966, 1.5707963267948966.nextUp())
private val unitRange = FloatInterval(-1.0, 1.0)

// A missing tangent bound leaves both sides open around a possible pole.
internal fun circularImage(
    function: CircularFunction,
    lower: Double,
    upper: Double,
    step: () -> Unit,
): FloatInterval? = when (function) {
    CircularFunction.SIN -> waveImage(lower, upper, phase = 0, step)
    CircularFunction.COS -> waveImage(lower, upper, phase = 1, step)
    CircularFunction.TAN -> tangentImage(lower, upper, step)
    CircularFunction.ASIN, CircularFunction.ACOS, CircularFunction.ATAN ->
        inverseCircularImage(function, lower, upper, step)
}

private fun waveImage(lower: Double, upper: Double, phase: Int, step: () -> Unit): FloatInterval {
    if (lower == upper) return if (lower.isFinite()) waveAt(lower, phase, step) else unitRange
    val turns = quarterTurns(lower, upper) ?: return unitRange
    val hasMinimum = turns.containsPhase(3 - phase)
    val hasMaximum = turns.containsPhase(1 - phase)
    if (hasMinimum && hasMaximum) return unitRange
    val left = waveAt(lower, phase, step)
    val right = waveAt(upper, phase, step)
    val lo = if (hasMinimum) -1.0 else minOf(left.lo, right.lo)
    val hi = if (hasMaximum) 1.0 else maxOf(left.hi, right.hi)
    return FloatInterval(lo, hi)
}

private fun tangentImage(lower: Double, upper: Double, step: () -> Unit): FloatInterval? {
    if (lower == upper) {
        if (!lower.isFinite()) return null
        val cos = waveAt(lower, 1, step)
        return waveAt(lower, 0, step).divide(cos)
    }
    val turns = quarterTurns(lower, upper) ?: return null
    if (turns.containsPhase(1) || turns.containsPhase(3)) return null
    val left = waveAt(lower, 0, step).divide(waveAt(lower, 1, step)) ?: return null
    val right = waveAt(upper, 0, step).divide(waveAt(upper, 1, step)) ?: return null
    return FloatInterval(left.lo, right.hi)
}

private fun quarterTurns(lower: Double, upper: Double): LongRange? {
    if (!lower.isFinite() || !upper.isFinite()) return null
    val first = (lower / if (lower < 0.0) halfPiBounds.lo else halfPiBounds.hi).nextDown()
    val last = (upper / if (upper < 0.0) halfPiBounds.hi else halfPiBounds.lo).nextUp()
    // Beyond the exactly representable turn indices, their residues cannot narrow the global image.
    if (maxOf(abs(first), abs(last)) > INTEGRAL_DOUBLE_LIMIT) return null
    return ceil(first).toLong()..floor(last).toLong()
}

private fun LongRange.containsPhase(phase: Int): Boolean =
    first + ((phase - first) and 3L) <= last

private fun waveAt(value: Double, phase: Int, step: () -> Unit): FloatInterval {
    if (!value.isFinite()) return unitRange
    if (value == 0.0) return pointInterval(phase.toDouble())
    val turns = round(value / halfPiBounds.lo)
    if (abs(turns) > FAST_REDUCE_LIMIT) return waveAtLarge(value, phase, step)
    val shift = checkNotNull(halfPiBounds.outwardProduct(pointInterval(turns)))
    val argument = checkNotNull(pointInterval(value).outwardSum(shift.reflected()))
    if (argument.lo < -1.0 || argument.hi > 1.0) return unitRange
    val quadrant = ((turns.toLong() + phase) and 3L).toInt()
    return evalReducedQuadrant(quadrant, argument, step)
}

private fun evalReducedQuadrant(quadrant: Int, argument: FloatInterval, step: () -> Unit): FloatInterval {
    val image = if (quadrant and 1 == 0) {
        FloatInterval(waveSeries(argument.lo, 1, step).lo, waveSeries(argument.hi, 1, step).hi)
    } else {
        val near = if (0.0 in argument) 0.0 else minOf(abs(argument.lo), abs(argument.hi))
        val far = maxOf(abs(argument.lo), abs(argument.hi))
        FloatInterval(waveSeries(far, 0, step).lo, waveSeries(near, 0, step).hi)
    }
    val signed = if (quadrant < 2) image else image.reflected()
    return FloatInterval(maxOf(unitRange.lo, signed.lo), minOf(unitRange.hi, signed.hi))
}

// Payne-Hanek outward range reduction for finite binary64 arguments above FAST_REDUCE_LIMIT.
private fun waveAtLarge(value: Double, phase: Int, step: () -> Unit): FloatInterval {
    step()
    val bits = value.toBits()
    val negative = bits < 0L
    val rawExp = ((bits ushr 52) and 0x7FFL).toInt()
    val exp = rawExp - 1023 - 52
    val mantissa = bigIntOf((1L shl 52) or (bits and 0x000F_FFFF_FFFF_FFFFL))
    val (invLo, invHi) = invHalfPiScaled
    val scaledLo: BigInt
    val scaledHi: BigInt
    if (exp >= 0) {
        val magnitude = mantissa shl exp
        scaledLo = magnitude * invLo
        scaledHi = magnitude * invHi
    } else {
        val shift = -exp
        scaledLo = (mantissa * invLo) shr shift
        val rawHi = mantissa * invHi
        val shiftedHi = rawHi shr shift
        scaledHi = if ((shiftedHi shl shift) < rawHi) shiftedHi + BIG_ONE else shiftedHi
    }
    val n = (scaledLo + PAYNE_HALF) shr PAYNE_SCALE_BITS
    val base = n shl PAYNE_SCALE_BITS
    val remLo = scaledLo - base
    val remHi = scaledHi - base
    val shift = PAYNE_SCALE_BITS - PAYNE_OUT_BITS
    val fracLoInt = floorShiftRight(remLo, shift)
    val fracHiInt = ceilShiftRight(remHi, shift)
    val fracLo = (fracLoInt.toLongExact().toDouble() * PAYNE_INV_OUT_SCALE).nextDown()
    val fracHi = (fracHiInt.toLongExact().toDouble() * PAYNE_INV_OUT_SCALE).nextUp()
    if (!fracLo.isFinite() || !fracHi.isFinite() || fracLo < -0.75 || fracHi > 0.75) return unitRange
    val rawArg = checkNotNull(FloatInterval(fracLo, fracHi).outwardProduct(halfPiBounds))
    if (rawArg.lo < -1.0 || rawArg.hi > 1.0) return unitRange
    val nMod4 = n.remainderOf(BIG_FOUR).toLongExact().toInt()
    val signedNMod4 = if (negative) (4 - nMod4) and 3 else nMod4
    val argument = if (negative) rawArg.reflected() else rawArg
    val quadrant = (signedNMod4 + phase) and 3
    return evalReducedQuadrant(quadrant, argument, step)
}

private fun floorShiftRight(value: BigInt, bits: Int): BigInt {
    if (value >= BIG_ZERO) return value shr bits
    val mag = -value
    val shifted = mag shr bits
    val hasRem = (mag - (shifted shl bits)) > BIG_ZERO
    return if (hasRem) -(shifted + BIG_ONE) else -shifted
}

private fun ceilShiftRight(value: BigInt, bits: Int): BigInt = -floorShiftRight(-value, bits)

private const val PAYNE_SCALE_BITS = 1200
private const val PAYNE_GUARD_BITS = 1260
private const val PAYNE_OUT_BITS = 56
private const val PAYNE_INV_OUT_SCALE = 1.0 / (1L shl PAYNE_OUT_BITS).toDouble()
private val PAYNE_HALF = BIG_ONE shl (PAYNE_SCALE_BITS - 1)
private val BIG_FOUR = bigIntOf(4L)

// An outward integer enclosure [lo, hi] of pi * 2^[scaleBits] via Machin's formula, with one [step] per series term.
internal fun machinPi(scaleBits: Int, step: () -> Unit): Pair<BigInt, BigInt> {
    fun atanRecipBounds(m: Long): Pair<BigInt, BigInt> {
        val mBig = bigIntOf(m)
        val mSq = bigIntOf(m * m)
        val scale = BIG_ONE shl scaleBits
        var term = scale / mBig
        var sumLo = BIG_ZERO
        var sumHi = BIG_ZERO
        var k = 0L
        while (term > BIG_ZERO) {
            step()
            val denom = bigIntOf(2L * k + 1L)
            // True term_k lies in [term, term + k + 1] because each integer division drops at most 1.
            val termHi = term + bigIntOf(k + 1L)
            val qLo = term / denom
            val qHi = (termHi + denom - BIG_ONE) / denom
            if (k and 1L == 0L) {
                sumLo += qLo
                sumHi += qHi
            } else {
                sumLo -= qHi
                sumHi -= qLo
            }
            term /= mSq
            k++
        }
        // Remaining alternating tail has magnitude at most the next term <= (k + 1) / (2k + 1) <= 1.
        sumLo -= BIG_ONE
        sumHi += BIG_ONE
        return sumLo to sumHi
    }
    val (a5Lo, a5Hi) = atanRecipBounds(5L)
    val (a239Lo, a239Hi) = atanRecipBounds(239L)
    val piLo = bigIntOf(16L) * a5Lo - bigIntOf(4L) * a239Hi
    val piHi = bigIntOf(16L) * a5Hi - bigIntOf(4L) * a239Lo
    return piLo to piHi
}

// Lazily computed outward integer enclosure [lo, hi] of (2 / pi) * 2^PAYNE_SCALE_BITS.
private val invHalfPiScaled: Pair<BigInt, BigInt> by lazy {
    val (piLo, piHi) = machinPi(PAYNE_GUARD_BITS) {}
    val num = BIG_ONE shl (PAYNE_SCALE_BITS + PAYNE_GUARD_BITS + 1)
    val invLo = num / piHi
    val invHi = (num + piLo - BIG_ONE) / piLo
    invLo to invHi
}

private fun waveSeries(value: Double, power: Int, step: () -> Unit): FloatInterval {
    if (value == 0.0) return pointInterval(1.0 - power)
    val magnitude = pointInterval(abs(value))
    val square = checkNotNull(magnitude.outwardProduct(magnitude))
    var term = if (power == 0) pointInterval(1.0) else magnitude
    val enclosure = alternatingBounds(term, 9, step) { index ->
        val degree = 2 * index + power
        val denominator = pointInterval((degree * (degree - 1)).toDouble())
        term = checkNotNull(checkNotNull(term.outwardProduct(square)).divide(denominator))
        term
    }
    return if (value < 0.0 && power == 1) enclosure.reflected() else enclosure
}

// Odd and even partial sums bracket the limit when the exact term magnitudes decrease.
internal inline fun alternatingBounds(
    first: FloatInterval,
    lastOdd: Int,
    step: () -> Unit,
    term: (Int) -> FloatInterval,
): FloatInterval {
    var sum = first
    var upper = first.hi
    for (index in 1..lastOdd) {
        step()
        val magnitude = term(index)
        sum = checkNotNull(sum.outwardSum(if (index and 1 == 0) magnitude else magnitude.reflected()))
        if (index and 1 == 0) upper = sum.hi
    }
    return FloatInterval(sum.lo, upper)
}

internal fun pointInterval(value: Double): FloatInterval = FloatInterval(value, value)

internal fun FloatInterval.reflected(): FloatInterval = FloatInterval(-hi, -lo)

internal fun FloatInterval.divide(other: FloatInterval): FloatInterval? {
    if (0.0 in other) return null
    val a = lo / other.lo
    val b = lo / other.hi
    val c = hi / other.lo
    val d = hi / other.hi
    val lower = minOf(a, b, c, d).nextDown()
    val upper = maxOf(a, b, c, d).nextUp()
    return if (lower.isFinite() && upper.isFinite()) FloatInterval(lower, upper) else null
}

private const val FAST_REDUCE_LIMIT = 1024.0
