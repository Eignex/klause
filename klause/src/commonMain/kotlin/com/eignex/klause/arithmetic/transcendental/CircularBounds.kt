package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round

internal enum class CircularFunction {
    SIN,
    COS,
    TAN,
    ASIN,
    ACOS,
    ATAN,
}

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
    val turns = quarterTurns(lower, upper) ?: return unitRange
    val hasMinimum = turns.containsPhase(3 - phase)
    val hasMaximum = turns.containsPhase(1 - phase)
    if (hasMinimum && hasMaximum) return unitRange
    val left = waveAt(lower, phase, step)
    val right = if (lower == upper) left else waveAt(upper, phase, step)
    val lo = if (hasMinimum) -1.0 else minOf(left.lo, right.lo)
    val hi = if (hasMaximum) 1.0 else maxOf(left.hi, right.hi)
    return FloatInterval(lo, hi)
}

private fun tangentImage(lower: Double, upper: Double, step: () -> Unit): FloatInterval? {
    val turns = quarterTurns(lower, upper) ?: return null
    if (turns.containsPhase(1) || turns.containsPhase(3)) return null
    val left = waveAt(lower, 0, step).divide(waveAt(lower, 1, step)) ?: return null
    val right = if (lower == upper) left else waveAt(upper, 0, step).divide(waveAt(upper, 1, step)) ?: return null
    return FloatInterval(left.lo, right.hi)
}

private fun quarterTurns(lower: Double, upper: Double): LongRange? {
    val first = (lower / if (lower < 0.0) halfPiBounds.lo else halfPiBounds.hi).nextDown()
    val last = (upper / if (upper < 0.0) halfPiBounds.hi else halfPiBounds.lo).nextUp()
    if (maxOf(abs(first), abs(last)) > EXACT_PHASE_LIMIT) return null
    return ceil(first).toLong()..floor(last).toLong()
}

private fun LongRange.containsPhase(phase: Int): Boolean =
    first + ((phase - first) and 3L) <= last

private fun waveAt(value: Double, phase: Int, step: () -> Unit): FloatInterval {
    if (value == 0.0) return pointInterval(phase.toDouble())
    val turns = round(value / halfPiBounds.lo)
    if (abs(turns) > EXACT_PHASE_LIMIT) return unitRange
    val shift = checkNotNull(halfPiBounds.outwardProduct(pointInterval(turns)))
    val argument = checkNotNull(pointInterval(value).outwardSum(shift.reflected()))
    if (argument.lo < -1.0 || argument.hi > 1.0) return unitRange
    val quadrant = ((turns.toLong() + phase) and 3L).toInt()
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

// Beyond the exactly representable turn indices, their residues cannot narrow the global image.
private const val EXACT_PHASE_LIMIT = 4503599627370496.0
