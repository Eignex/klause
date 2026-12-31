package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.numeric.outwardSum
import com.eignex.klause.util.real.CircularFunction
import kotlin.math.nextDown
import kotlin.math.nextUp

private val piBounds = FloatInterval(halfPiBounds.lo * 2.0, halfPiBounds.hi * 2.0)
private val rightQuadrant = FloatInterval(0.0, halfPiBounds.hi)

internal fun atan2Image(
    ordinateLower: Double,
    ordinateUpper: Double,
    abscissaLower: Double,
    abscissaUpper: Double,
    negativeZeroOrdinate: Boolean?,
    negativeZeroAbscissa: Boolean?,
    ordinateIncludesZero: Boolean = true,
    abscissaIncludesZero: Boolean = true,
    step: () -> Unit,
): FloatInterval {
    var lower = piBounds.hi
    var upper = -piBounds.hi
    fun include(interval: FloatInterval) {
        lower = minOf(lower, interval.lo)
        upper = maxOf(upper, interval.hi)
    }
    fun includeHemisphere(nearOrdinate: Double, farOrdinate: Double, negative: Boolean) {
        fun includeQuadrant(image: FloatInterval) = include(if (negative) image.reflected() else image)

        if (abscissaUpper > 0.0) {
            includeQuadrant(acuteAngles(nearOrdinate, farOrdinate, maxOf(0.0, abscissaLower), abscissaUpper, step))
        }
        if (abscissaLower < 0.0) {
            val acute = acuteAngles(nearOrdinate, farOrdinate, maxOf(0.0, -abscissaUpper), -abscissaLower, step)
            includeQuadrant(checkNotNull(piBounds.outwardSum(acute.reflected())))
        }
        if (abscissaLower <= 0.0 && abscissaUpper >= 0.0) includeQuadrant(halfPiBounds)
    }

    if (ordinateUpper > 0.0) includeHemisphere(maxOf(0.0, ordinateLower), ordinateUpper, negative = false)
    if (ordinateLower < 0.0) includeHemisphere(maxOf(0.0, -ordinateUpper), -ordinateLower, negative = true)
    if (ordinateIncludesZero && ordinateLower <= 0.0 && ordinateUpper >= 0.0) {
        val origin = abscissaIncludesZero && abscissaLower <= 0.0 && abscissaUpper >= 0.0
        if (abscissaUpper > 0.0 || (origin && negativeZeroAbscissa != true)) include(pointInterval(0.0))
        if (abscissaLower < 0.0 || (origin && negativeZeroAbscissa != false)) {
            if (negativeZeroOrdinate != true) include(piBounds)
            if (negativeZeroOrdinate != false) include(piBounds.reflected())
        }
    }
    return FloatInterval(maxOf(lower, -piBounds.hi), minOf(upper, piBounds.hi))
}

private fun acuteAngles(
    nearOrdinate: Double,
    farOrdinate: Double,
    nearAbscissa: Double,
    farAbscissa: Double,
    step: () -> Unit,
): FloatInterval = FloatInterval(acuteAngle(nearOrdinate, farAbscissa, step).lo,
    acuteAngle(farOrdinate, nearAbscissa, step).hi)

private fun acuteAngle(ordinate: Double, abscissa: Double, step: () -> Unit): FloatInterval {
    val steep = ordinate > abscissa
    val numerator = minOf(ordinate, abscissa)
    val denominator = maxOf(ordinate, abscissa)
    if (denominator == 0.0 || numerator == Double.POSITIVE_INFINITY) return rightQuadrant
    // The smaller-over-larger ratio cannot overflow at an axis.
    val ratio = numerator / denominator
    val angle = checkNotNull(inverseCircularImage(CircularFunction.ATAN, maxOf(0.0, ratio.nextDown()),
        minOf(1.0, ratio.nextUp()), step))
    val image = if (steep) checkNotNull(halfPiBounds.outwardSum(angle.reflected())) else angle
    return FloatInterval(maxOf(0.0, image.lo), minOf(halfPiBounds.hi, image.hi))
}
