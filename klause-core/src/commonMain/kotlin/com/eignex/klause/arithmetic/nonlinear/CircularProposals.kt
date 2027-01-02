package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.real.CircularFunction
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.acos
import kotlin.math.asin
import kotlin.math.atan
import kotlin.math.ceil
import kotlin.math.cos
import kotlin.math.floor
import kotlin.math.round
import kotlin.math.sin
import kotlin.math.tan

@InternalKlauseApi
fun CircularFunction.approximate(argument: Double): Double = when (this) {
    CircularFunction.SIN -> sin(argument)
    CircularFunction.COS -> cos(argument)
    CircularFunction.TAN -> tan(argument)
    CircularFunction.ASIN -> asin(argument)
    CircularFunction.ACOS -> acos(argument)
    CircularFunction.ATAN -> atan(argument)
}

// Floating library values only propose source points. They do not narrow an LP envelope.
@InternalKlauseApi
fun CircularFunction.inverseNear(
    value: Double,
    argument: Double,
    lower: Double = Double.NEGATIVE_INFINITY,
    upper: Double = Double.POSITIVE_INFINITY,
): Double {
    fun periodic(angle: Double, period: Double): Double {
        val first = ceil((lower - angle) / period)
        val last = floor((upper - angle) / period)
        val nearest = round((argument - angle) / period)
        val turns = if (first <= last) nearest.coerceIn(first, last) else nearest
        return angle + period * turns
    }

    fun nearestPeriod(first: Double, second: Double): Double {
        val a = periodic(first, 2.0 * PI)
        val b = periodic(second, 2.0 * PI)
        if (a in lower..upper && (b !in lower..upper || abs(a - argument) <= abs(b - argument))) return a
        if (b in lower..upper) return b
        return if (abs(a - a.coerceIn(lower, upper)) <= abs(b - b.coerceIn(lower, upper))) a else b
    }

    return when (this) {
        CircularFunction.SIN -> {
            val angle = asin(value.coerceIn(-1.0, 1.0))
            nearestPeriod(angle, PI - angle)
        }
        CircularFunction.COS -> {
            val angle = acos(value.coerceIn(-1.0, 1.0))
            nearestPeriod(angle, -angle)
        }
        CircularFunction.TAN -> periodic(atan(value), PI)
        CircularFunction.ASIN -> sin(value.coerceIn(-PI * 0.5, PI * 0.5))
        CircularFunction.ACOS -> cos(value.coerceIn(0.0, PI))
        CircularFunction.ATAN -> tan(value)
    }.coerceIn(lower, upper)
}
