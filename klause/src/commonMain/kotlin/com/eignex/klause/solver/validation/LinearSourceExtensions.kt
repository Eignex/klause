package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

private class RayCheck(
    val base: List<BigFraction>,
    val direction: List<BigFraction>,
    val absolute: BigFraction,
    val relative: BigFraction,
    val stopped: () -> Boolean,
) {
    fun withinBound(bound: BigFraction?, miss: BigFraction): Boolean =
        bound == null || miss <= absolute || miss <= relative * bound.magnitude()

    fun at(column: Int) = LinearRayValue(base[column], direction[column])

    fun matches(column: Int, expected: LinearRayValue): Boolean =
        at(column).withinValueBand(expected, absolute, relative)
}

// The best one-member window leaves the second-largest magnitude outside. A two-member window leaves the
// third-largest outside if it can contain the two largest together, and otherwise leaves at least the second.
internal fun <T> LinearSourceExtension.OrderedSet.requiredZeroSlack(
    zero: T,
    order: Comparator<T>,
    magnitudeAt: (Int) -> T,
    stopped: () -> Boolean,
): T? {
    var largest = zero
    var second = zero
    var third = zero
    var firstPosition = -1
    var secondPosition = -1
    for ((position, column) in columns.withIndex()) {
        if (stopped()) return null
        val magnitude = magnitudeAt(column)
        when {
            order.compare(magnitude, largest) > 0 -> {
                third = second
                second = largest
                secondPosition = firstPosition
                largest = magnitude
                firstPosition = position
            }

            order.compare(magnitude, second) > 0 -> {
                third = second
                second = magnitude
                secondPosition = position
            }

            order.compare(magnitude, third) > 0 -> third = magnitude
        }
    }
    val neighboring = firstPosition == secondPosition + 1 || secondPosition == firstPosition + 1
    return if (adjacentPair && neighboring) third else second
}

internal fun LinearSourceProblem.extensionsPermitRecession(
    base: List<BigFraction>,
    direction: List<BigFraction>,
    stop: ExecutionControl,
): Boolean {
    val tolerance = semantics.effective.feasibilityTolerance
    val zeroSlack = tolerance?.absolute?.fraction() ?: BigFraction.ZERO
    val relative = tolerance?.relative?.fraction() ?: BigFraction.ZERO
    fun stopped(): Boolean {
        stop.charge(1L)
        return stop()
    }
    val ray = RayCheck(base, direction, zeroSlack, relative, ::stopped)
    return extensions.all { extension ->
        if (stopped()) return false
        when (extension) {
            is LinearSourceExtension.Logical -> extension.holdsAlong(base, direction, ::stopped)

            is LinearSourceExtension.OrderedSet -> {
                val miss = extension.requiredZeroSlack(BigFraction.ZERO, BigFraction::compareTo, { column ->
                    if (direction[column].isZero && base[column].magnitude() <= zeroSlack) BigFraction.ZERO
                    else BigFraction.ONE
                }, ::stopped)
                miss?.isZero == true
            }

            is LinearSourceExtension.Extremum -> extension.permitsRecession(ray)
            is LinearSourceExtension.Piecewise -> extension.permitsRecession(ray)
            is LinearSourceExtension.AbsoluteSum -> extension.permitsRecession(ray)
            is LinearSourceExtension.NonzeroCount -> {
                val count = extension.operands.count { column ->
                    if (stopped()) return false
                    !base[column].isZero || !direction[column].isZero
                }
                ray.matches(extension.result, LinearRayValue(BigFraction.ofLong(count.toLong()), BigFraction.ZERO))
            }
            is LinearSourceExtension.BooleanFold -> true

            is LinearSourceExtension.Complementarity -> extension.permitsRecession(ray)

            is LinearSourceExtension.SemiRange -> when (direction[extension.column].signum()) {
                -1 -> extension.lower == null
                1 -> extension.upper == null
                else -> true
            }
        }
    }
}

private fun LinearSourceExtension.Complementarity.permitsRecession(ray: RayCheck): Boolean {
    val absolute = ray.absolute
    val activity = ray.base[body]
    val activityDirection = ray.direction[body].signum()
    if (ray.relative >= BigFraction.ONE || (activityDirection == 0 && activity.magnitude() <= absolute)) return true
    val value = ray.base[column]
    val valueDirection = ray.direction[column].signum()
    val lowerBound = lower?.fraction()
    val upperBound = upper?.fraction()
    val atLower = lowerBound != null && ray.withinBound(lowerBound, (value - lowerBound).positivePart())
    val atUpper = upperBound != null && ray.withinBound(upperBound, (upperBound - value).positivePart())
    if (atLower && atUpper && valueDirection == 0) return true
    val lowerRay = atLower && valueDirection <= 0 && activityDirection >= 0 && activity >= absolute.negated()
    val upperRay = atUpper && valueDirection >= 0 && activityDirection <= 0 && activity <= absolute
    return lowerRay || upperRay
}
private fun BigFraction.positivePart(): BigFraction = if (this < BigFraction.ZERO) BigFraction.ZERO else this

private fun LinearSourceExtension.Extremum.permitsRecession(ray: RayCheck): Boolean {
    if (ray.relative >= BigFraction.ONE) return true
    var expected = constant?.let { LinearRayValue(it.fraction(), BigFraction.ZERO) }
    for (operand in operands) {
        if (ray.stopped()) return false
        val coordinate = ray.at(operand.column)
        val value = if (operand.negated) coordinate.negated() else coordinate
        if (expected == null || (value > expected) == maximum) expected = value
    }
    return ray.matches(result, requireNotNull(expected))
}

private fun LinearSourceExtension.Piecewise.permitsRecession(ray: RayCheck): Boolean {
    val x = ray.base[input]
    val step = ray.direction[input]
    for (segment in segments) {
        if (ray.stopped()) return false
        if (!segment.containsTail(x, step, ray)) continue
        if (ray.matches(result, LinearRayValue(segment.value(x), segment.slope * step))) return true
    }
    return false
}

private fun LinearSourceExtension.Piecewise.Segment.containsTail(
    origin: BigFraction,
    slope: BigFraction,
    check: RayCheck,
): Boolean = when (slope.signum()) {
    -1 -> lower == null
    1 -> upper == null
    else -> check.withinBound(lower, lower?.let { (it - origin).positivePart() } ?: BigFraction.ZERO) &&
        check.withinBound(upper, upper?.let { (origin - it).positivePart() } ?: BigFraction.ZERO)
}

private fun LinearSourceExtension.AbsoluteSum.permitsRecession(ray: RayCheck): Boolean {
    if (ray.relative >= BigFraction.ONE) return true
    var norm = LinearRayValue(BigFraction.ZERO, BigFraction.ZERO)
    for (column in operands) {
        if (ray.stopped()) return false
        norm += ray.at(column).magnitude()
    }
    return ray.matches(result, norm)
}

// Linear functions of the ray parameter are ordered by slope, then intercept, on the tail of the ray.
internal class LinearRayValue(private val origin: BigFraction, private val slope: BigFraction) :
    Comparable<LinearRayValue> {
    override fun compareTo(other: LinearRayValue): Int = slope.compareTo(other.slope).takeIf { it != 0 }
        ?: origin.compareTo(other.origin)

    operator fun plus(other: LinearRayValue) = LinearRayValue(origin + other.origin, slope + other.slope)

    fun negated() = LinearRayValue(origin.negated(), slope.negated())

    fun magnitude(): LinearRayValue = if (slope.signum() < 0 || (slope.isZero && origin.signum() < 0))
        negated() else this

    fun withinValueBand(expected: LinearRayValue, absolute: BigFraction, relative: BigFraction): Boolean {
        val miss = (this + expected.negated()).magnitude()
        if (miss.slope.isZero && miss.origin <= absolute) return true
        val scale = magnitude() + expected.magnitude()
        return miss <= LinearRayValue(relative * scale.origin, relative * scale.slope)
    }
}
