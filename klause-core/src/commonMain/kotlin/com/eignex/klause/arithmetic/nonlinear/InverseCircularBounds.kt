package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.numeric.outwardProduct
import com.eignex.klause.util.numeric.outwardSum
import com.eignex.klause.util.real.CircularFunction
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

internal fun inverseCircularImage(
    function: CircularFunction,
    lower: Double,
    upper: Double,
    step: () -> Unit,
): FloatInterval? {
    if (function == CircularFunction.ATAN) {
        val left = arctangent(lower, step)
        val right = if (lower == upper) left else arctangent(upper, step)
        return FloatInterval(left.lo, right.hi)
    }
    if (lower > 1.0 || upper < -1.0) return null
    val lo = maxOf(-1.0, lower)
    val hi = minOf(1.0, upper)
    return if (function == CircularFunction.ASIN) {
        val left = arcsine(lo, step)
        val right = if (lo == hi) left else arcsine(hi, step)
        FloatInterval(left.lo, right.hi)
    } else {
        val left = arccosine(hi, step)
        val right = if (lo == hi) left else arccosine(lo, step)
        FloatInterval(left.lo, right.hi)
    }
}

private fun arctangent(value: Double, step: () -> Unit): FloatInterval = when {
    value < 0.0 -> arctangent(-value, step).reflected()
    value == Double.POSITIVE_INFINITY -> halfPiBounds
    value <= 1.0 -> arctangentUnit(value, step)
    else -> {
        val reciprocal = checkNotNull(pointInterval(1.0).divide(pointInterval(value)))
        val lower = arctangentUnit(maxOf(0.0, reciprocal.lo), step).lo
        val upper = arctangentUnit(reciprocal.hi, step).hi
        checkNotNull(halfPiBounds.outwardSum(FloatInterval(-upper, -lower)))
    }
}

private fun arctangentUnit(value: Double, step: () -> Unit): FloatInterval {
    if (value == 0.0) return pointInterval(0.0)
    val argument = pointInterval(value)
    val square = checkNotNull(argument.outwardProduct(argument))
    val root = checkNotNull(pointInterval(1.0).outwardSum(square)).positiveRoot()
    // The half-angle identity keeps the argument of the alternating series below one half.
    val reduced = checkNotNull(argument.divide(checkNotNull(pointInterval(1.0).outwardSum(root))))
    return FloatInterval((2.0 * arctangentSeries(maxOf(0.0, reduced.lo), step).lo).nextDown(),
        (2.0 * arctangentSeries(reduced.hi, step).hi).nextUp())
}

private fun arctangentSeries(value: Double, step: () -> Unit): FloatInterval {
    val argument = pointInterval(value)
    val square = checkNotNull(argument.outwardProduct(argument))
    var power = argument
    return alternatingBounds(argument, 23, step) { term ->
        power = checkNotNull(power.outwardProduct(square))
        checkNotNull(power.divide(pointInterval((2 * term + 1).toDouble())))
    }
}

private fun arcsine(value: Double, step: () -> Unit): FloatInterval = when {
    value < 0.0 -> arcsine(-value, step).reflected()
    value == 0.0 -> pointInterval(0.0)
    value == 1.0 -> halfPiBounds
    else -> {
        val root = checkNotNull(oneMinus(value).outwardProduct(onePlus(value))).positiveRoot()
        val ratio = checkNotNull(pointInterval(value).divide(root))
        FloatInterval(arctangent(maxOf(0.0, ratio.lo), step).lo, arctangent(ratio.hi, step).hi)
    }
}

private fun arccosine(value: Double, step: () -> Unit): FloatInterval {
    if (value < 0.0) {
        val pi = checkNotNull(halfPiBounds.outwardProduct(pointInterval(2.0)))
        return checkNotNull(pi.outwardSum(arccosine(-value, step).reflected()))
    }
    if (value == 1.0) return pointInterval(0.0)
    if (value == 0.0) return halfPiBounds
    val root = checkNotNull(oneMinus(value).divide(onePlus(value))).positiveRoot()
    return FloatInterval((2.0 * arctangent(root.lo, step).lo).nextDown(),
        (2.0 * arctangent(root.hi, step).hi).nextUp())
}

private fun oneMinus(value: Double): FloatInterval =
    checkNotNull(pointInterval(1.0).outwardSum(pointInterval(-value)))

private fun onePlus(value: Double): FloatInterval =
    checkNotNull(pointInterval(1.0).outwardSum(pointInterval(value)))

private fun FloatInterval.positiveRoot(): FloatInterval =
    FloatInterval(sqrt(maxOf(0.0, lo)).nextDown().coerceAtLeast(0.0), sqrt(hi).nextUp())
