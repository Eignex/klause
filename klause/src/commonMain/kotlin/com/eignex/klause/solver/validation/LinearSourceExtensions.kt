package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

private open class ToleranceCheck(val absolute: BigFraction, val relative: BigFraction, val stopped: () -> Boolean) {
    fun withinBound(bound: BigFraction?, miss: BigFraction): Boolean =
        bound == null || miss <= absolute || miss <= relative * bound.magnitude()
}

private class PointCheck(
    val values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
) : ToleranceCheck(absolute, relative, stopped) {
    fun valueMiss(column: Int, expected: BigFraction): BigFraction? {
        val result = values[column]
        val miss = (result - expected).magnitude()
        return miss.takeIf { it <= absolute || it <= relative * (result.magnitude() + expected.magnitude()) }
    }
}

private class RayCheck(
    val base: List<BigFraction>,
    val direction: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
) : ToleranceCheck(absolute, relative, stopped) {
    fun at(column: Int) = LinearRayValue(base[column], direction[column])

    fun matches(column: Int, expected: LinearRayValue): Boolean =
        at(column).withinValueBand(expected, absolute, relative)
}

internal fun LinearSourceProblem.extensionViolation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    val point = PointCheck(values, absolute, relative, stopped)
    var violation = BigFraction.ZERO
    for (extension in extensions) {
        if (stopped()) return null
        val missed = extension.violation(point) ?: return null
        if (missed > violation) violation = missed
    }
    return violation
}

internal fun LinearSourceExtension.pointViolation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? = violation(PointCheck(values, absolute, relative, stopped))

private fun LinearSourceExtension.violation(point: PointCheck): BigFraction? = when (this) {
    is LinearSourceExtension.Logical -> {
        if (!holds(point.values, stopped = point.stopped)) return null
        BigFraction.ZERO
    }

    is LinearSourceExtension.OrderedSet -> {
        val miss = requiredZeroSlack(BigFraction.ZERO, BigFraction::compareTo, { point.values[it].magnitude() },
            point.stopped) ?: return null
        if (miss > point.absolute) return null
        miss
    }

    is LinearSourceExtension.SemiRange -> violation(point)
    is LinearSourceExtension.Complementarity -> violation(point)
    is LinearSourceExtension.Extremum -> violation(point)
    is LinearSourceExtension.AbsoluteSum -> violation(point)
    is LinearSourceExtension.NonzeroCount -> {
        val count = countNonzero({ !point.values[it].isZero }, point.stopped) ?: return null
        point.valueMiss(result, count)
    }
    is LinearSourceExtension.Piecewise -> violation(point)

    is LinearSourceExtension.BooleanFold -> {
        if (!holds(point)) return null
        BigFraction.ZERO
    }
}

private fun LinearSourceExtension.SemiRange.violation(point: PointCheck): BigFraction? {
    val value = point.values[column]
    val lowerBound = lower?.fraction()
    val upperBound = upper?.fraction()
    val lowerMiss = lowerBound?.let { (it - value).positivePart() } ?: BigFraction.ZERO
    val upperMiss = upperBound?.let { (value - it).positivePart() } ?: BigFraction.ZERO
    val active = point.withinBound(lowerBound, lowerMiss) && point.withinBound(upperBound, upperMiss)
    val zeroMiss = value.magnitude()
    val atZero = zeroMiss <= point.absolute
    val activeMiss = if (lowerMiss > upperMiss) lowerMiss else upperMiss
    return when {
        active && atZero -> if (activeMiss < zeroMiss) activeMiss else zeroMiss
        active -> activeMiss
        atZero -> zeroMiss
        else -> null
    }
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
            is LinearSourceExtension.Logical -> extension.holds(base, direction, ::stopped)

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
                val count = extension.countNonzero({ !base[it].isZero || !direction[it].isZero }, ::stopped)
                    ?: return false
                ray.matches(extension.result, LinearRayValue(count, BigFraction.ZERO))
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

private fun LinearSourceExtension.Complementarity.violation(point: PointCheck): BigFraction? {
    val value = point.values[column]
    val activity = point.values[body]
    var best: BigFraction? = null
    fun admit(bound: BigFraction, endpoint: BigFraction, missedSign: BigFraction) {
        if (!point.withinBound(bound, endpoint) ||
            (missedSign > point.absolute && point.relative < BigFraction.ONE)
        ) return
        val missed = if (endpoint > missedSign) endpoint else missedSign
        if (best?.let { missed < it } != false) best = missed
    }
    admit(BigFraction.ZERO, BigFraction.ZERO, activity.magnitude())
    lower?.fraction()?.let { admit(it, (value - it).positivePart(), activity.negated().positivePart()) }
    upper?.fraction()?.let { admit(it, (it - value).positivePart(), activity.positivePart()) }
    return best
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
private fun BigFraction.magnitude(): BigFraction = if (this < BigFraction.ZERO) negated() else this
private fun BigFraction.positivePart(): BigFraction = if (this < BigFraction.ZERO) BigFraction.ZERO else this

private fun LinearSourceExtension.Extremum.violation(point: PointCheck): BigFraction? {
    var extreme = constant?.fraction()
    for (operand in operands) {
        if (point.stopped()) return null
        val coordinate = point.values[operand.column]
        val candidate = if (operand.negated) coordinate.negated() else coordinate
        if (extreme == null || (candidate > extreme) == maximum) extreme = candidate
    }
    return point.valueMiss(result, requireNotNull(extreme))
}

private fun LinearSourceExtension.BooleanFold.holds(point: PointCheck): Boolean {
    for (column in operands) {
        if (point.stopped()) return false
        if ((point.values[column] == BigFraction.ZERO) == conjunction) {
            return (point.values[result] == BigFraction.ZERO) == conjunction
        }
    }
    return (point.values[result] == BigFraction.ONE) == conjunction
}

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

private fun LinearSourceExtension.Piecewise.violation(point: PointCheck): BigFraction? {
    val x = point.values[input]
    var best: BigFraction? = null
    for (segment in segments) {
        if (point.stopped()) return null
        val lower = segment.lower
        val upper = segment.upper
        val lowerMiss = lower?.let { (it - x).positivePart() } ?: BigFraction.ZERO
        val upperMiss = upper?.let { (x - it).positivePart() } ?: BigFraction.ZERO
        if (!point.withinBound(lower, lowerMiss) || !point.withinBound(upper, upperMiss)) continue
        val valueMiss = point.valueMiss(result, segment.value(x)) ?: continue
        val boundMiss = if (lowerMiss > upperMiss) lowerMiss else upperMiss
        val miss = if (boundMiss > valueMiss) boundMiss else valueMiss
        if (best == null || miss < best) best = miss
    }
    return best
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
    check: ToleranceCheck,
): Boolean = when (slope.signum()) {
    -1 -> lower == null
    1 -> upper == null
    else -> check.withinBound(lower, lower?.let { (it - origin).positivePart() } ?: BigFraction.ZERO) &&
        check.withinBound(upper, upper?.let { (origin - it).positivePart() } ?: BigFraction.ZERO)
}

private fun LinearSourceExtension.AbsoluteSum.violation(point: PointCheck): BigFraction? {
    var norm = BigFraction.ZERO
    for (column in operands) {
        if (point.stopped()) return null
        norm += point.values[column].magnitude()
    }
    return point.valueMiss(result, norm)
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

private fun LinearSourceExtension.NonzeroCount.countNonzero(
    nonzero: (Int) -> Boolean,
    stopped: () -> Boolean,
): BigFraction? {
    var count = 0L
    for (column in operands) {
        if (stopped()) return null
        if (nonzero(column)) count++
    }
    return BigFraction.ofLong(count)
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
