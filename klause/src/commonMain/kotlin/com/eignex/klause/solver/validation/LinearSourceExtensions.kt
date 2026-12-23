package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceProblem.extensionViolation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    var violation = BigFraction.ZERO
    for (extension in extensions) {
        if (stopped()) return null
        val missed = extension.pointViolation(values, absolute, relative, stopped) ?: return null
        if (missed > violation) violation = missed
    }
    return violation
}

internal fun LinearSourceExtension.pointViolation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    return when (this) {
        is LinearSourceExtension.Logical -> {
            if (!holds(values, stopped = stopped)) return null
            BigFraction.ZERO
        }

        is LinearSourceExtension.OrderedSet -> {
            val miss = requiredZeroSlack(BigFraction.ZERO, BigFraction::compareTo, { values[it].magnitude() }, stopped)
                ?: return null
            if (miss > absolute) return null
            miss
        }

        is LinearSourceExtension.SemiRange -> violation(values[column], absolute, relative)

        is LinearSourceExtension.Complementarity -> violation(values, absolute, relative)

        is LinearSourceExtension.Extremum -> violation(values, absolute, relative, stopped)
        is LinearSourceExtension.AbsoluteSum -> violation(values, absolute, relative, stopped)
        is LinearSourceExtension.NonzeroCount -> {
            val count = countNonzero({ !values[it].isZero }, stopped) ?: return null
            valueMiss(values[result], count, absolute, relative)
        }
        is LinearSourceExtension.Piecewise -> violation(values, absolute, relative, stopped)

        is LinearSourceExtension.BooleanFold -> {
            if (!holds(values, stopped)) return null
            BigFraction.ZERO
        }
    }
}

private fun LinearSourceExtension.SemiRange.violation(
    value: BigFraction,
    absolute: BigFraction,
    relative: BigFraction,
): BigFraction? {
    val lowerBound = lower?.fraction()
    val upperBound = upper?.fraction()
    val lowerMiss = lowerBound?.let { (it - value).positivePart() } ?: BigFraction.ZERO
    val upperMiss = upperBound?.let { (value - it).positivePart() } ?: BigFraction.ZERO
    val active = withinBound(lowerBound, lowerMiss, absolute, relative) &&
        withinBound(upperBound, upperMiss, absolute, relative)
    val zeroMiss = value.magnitude()
    val atZero = zeroMiss <= absolute
    val activeMiss = if (lowerMiss > upperMiss) lowerMiss else upperMiss
    return when {
        active && atZero -> if (activeMiss < zeroMiss) activeMiss else zeroMiss
        active -> activeMiss
        atZero -> zeroMiss
        else -> null
    }
}

private fun withinBound(
    bound: BigFraction?,
    miss: BigFraction,
    absolute: BigFraction,
    relative: BigFraction,
): Boolean = bound == null || miss <= absolute || miss <= relative * bound.magnitude()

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

            is LinearSourceExtension.Extremum -> extension.permitsRecession(base, direction, zeroSlack, relative,
                ::stopped)
            is LinearSourceExtension.Piecewise -> extension.permitsRecession(base, direction, zeroSlack, relative,
                ::stopped)
            is LinearSourceExtension.AbsoluteSum -> extension.permitsRecession(base, direction, zeroSlack, relative,
                ::stopped)
            is LinearSourceExtension.NonzeroCount -> {
                val count = extension.countNonzero({ !base[it].isZero || !direction[it].isZero }, ::stopped)
                    ?: return false
                val result = extension.result
                LinearRayValue(base[result], direction[result])
                    .withinValueBand(LinearRayValue(count, BigFraction.ZERO), zeroSlack, relative)
            }
            is LinearSourceExtension.BooleanFold -> true

            is LinearSourceExtension.Complementarity -> extension.permitsRecession(base, direction, zeroSlack,
                relative)

            is LinearSourceExtension.SemiRange -> when (direction[extension.column].signum()) {
                -1 -> extension.lower == null
                1 -> extension.upper == null
                else -> true
            }
        }
    }
}

private fun LinearSourceExtension.Complementarity.violation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
): BigFraction? {
    val value = values[column]
    val activity = values[body]
    var best: BigFraction? = null
    fun admit(bound: BigFraction, endpoint: BigFraction, missedSign: BigFraction) {
        if (!withinBound(bound, endpoint, absolute, relative) ||
            (missedSign > absolute && relative < BigFraction.ONE)
        ) return
        val missed = if (endpoint > missedSign) endpoint else missedSign
        if (best?.let { missed < it } != false) best = missed
    }
    admit(BigFraction.ZERO, BigFraction.ZERO, activity.magnitude())
    lower?.fraction()?.let { admit(it, (value - it).positivePart(), activity.negated().positivePart()) }
    upper?.fraction()?.let { admit(it, (it - value).positivePart(), activity.positivePart()) }
    return best
}

private fun LinearSourceExtension.Complementarity.permitsRecession(
    base: List<BigFraction>,
    direction: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
): Boolean {
    val activity = base[body]
    val activityDirection = direction[body].signum()
    if (relative >= BigFraction.ONE || (activityDirection == 0 && activity.magnitude() <= absolute)) return true
    val value = base[column]
    val valueDirection = direction[column].signum()
    val lowerBound = lower?.fraction()
    val upperBound = upper?.fraction()
    val atLower = lowerBound != null && withinBound(lowerBound, (value - lowerBound).positivePart(), absolute, relative)
    val atUpper = upperBound != null && withinBound(upperBound, (upperBound - value).positivePart(), absolute, relative)
    if (atLower && atUpper && valueDirection == 0) return true
    val lowerRay = atLower && valueDirection <= 0 && activityDirection >= 0 && activity >= absolute.negated()
    val upperRay = atUpper && valueDirection >= 0 && activityDirection <= 0 && activity <= absolute
    return lowerRay || upperRay
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
private fun BigFraction.magnitude(): BigFraction = if (this < BigFraction.ZERO) negated() else this
private fun BigFraction.positivePart(): BigFraction = if (this < BigFraction.ZERO) BigFraction.ZERO else this

private fun LinearSourceExtension.Extremum.violation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    var extreme = constant?.fraction()
    for (operand in operands) {
        if (stopped()) return null
        val coordinate = values[operand.column]
        val candidate = if (operand.negated) coordinate.negated() else coordinate
        if (extreme == null || (candidate > extreme) == maximum) extreme = candidate
    }
    val expected = requireNotNull(extreme)
    return valueMiss(values[result], expected, absolute, relative)
}

private fun LinearSourceExtension.BooleanFold.holds(values: List<BigFraction>, stopped: () -> Boolean): Boolean {
    for (column in operands) {
        if (stopped()) return false
        if ((values[column] == BigFraction.ZERO) == conjunction) {
            return (values[result] == BigFraction.ZERO) == conjunction
        }
    }
    return (values[result] == BigFraction.ONE) == conjunction
}

private fun LinearSourceExtension.Extremum.permitsRecession(
    base: List<BigFraction>,
    direction: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): Boolean {
    if (relative >= BigFraction.ONE) return true
    var expected = constant?.let { LinearRayValue(it.fraction(), BigFraction.ZERO) }
    for (operand in operands) {
        if (stopped()) return false
        val ray = LinearRayValue(base[operand.column], direction[operand.column])
        val value = if (operand.negated) ray.negated() else ray
        if (expected == null || (value > expected) == maximum) expected = value
    }
    return LinearRayValue(base[result], direction[result]).withinValueBand(requireNotNull(expected), absolute, relative)
}

private fun LinearSourceExtension.Piecewise.violation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    val x = values[input]
    val y = values[result]
    var best: BigFraction? = null
    for (segment in segments) {
        if (stopped()) return null
        val lower = segment.lower
        val upper = segment.upper
        val lowerMiss = lower?.let { (it - x).positivePart() } ?: BigFraction.ZERO
        val upperMiss = upper?.let { (x - it).positivePart() } ?: BigFraction.ZERO
        if (!withinBound(lower, lowerMiss, absolute, relative) || !withinBound(upper, upperMiss, absolute, relative)) {
            continue
        }
        val valueMiss = valueMiss(y, segment.value(x), absolute, relative) ?: continue
        val boundMiss = if (lowerMiss > upperMiss) lowerMiss else upperMiss
        val miss = if (boundMiss > valueMiss) boundMiss else valueMiss
        if (best == null || miss < best) best = miss
    }
    return best
}

private fun LinearSourceExtension.Piecewise.permitsRecession(
    base: List<BigFraction>,
    direction: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): Boolean {
    val x = base[input]
    val step = direction[input]
    val output = LinearRayValue(base[result], direction[result])
    for (segment in segments) {
        if (stopped()) return false
        if (!segment.containsTail(x, step, absolute, relative)) continue
        val expected = LinearRayValue(segment.value(x), segment.slope * step)
        if (output.withinValueBand(expected, absolute, relative)) return true
    }
    return false
}

private fun LinearSourceExtension.Piecewise.Segment.containsTail(
    origin: BigFraction,
    slope: BigFraction,
    absolute: BigFraction,
    relative: BigFraction,
): Boolean = when (slope.signum()) {
    -1 -> lower == null
    1 -> upper == null
    else -> withinBound(lower, lower?.let { (it - origin).positivePart() } ?: BigFraction.ZERO, absolute, relative) &&
        withinBound(upper, upper?.let { (origin - it).positivePart() } ?: BigFraction.ZERO, absolute, relative)
}

private fun LinearSourceExtension.AbsoluteSum.violation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    var norm = BigFraction.ZERO
    for (column in operands) {
        if (stopped()) return null
        norm += values[column].magnitude()
    }
    return valueMiss(values[result], norm, absolute, relative)
}

private fun LinearSourceExtension.AbsoluteSum.permitsRecession(
    base: List<BigFraction>,
    direction: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stopped: () -> Boolean,
): Boolean {
    if (relative >= BigFraction.ONE) return true
    var norm = LinearRayValue(BigFraction.ZERO, BigFraction.ZERO)
    for (column in operands) {
        if (stopped()) return false
        norm += LinearRayValue(base[column], direction[column]).magnitude()
    }
    return LinearRayValue(base[result], direction[result]).withinValueBand(norm, absolute, relative)
}

private fun valueMiss(
    result: BigFraction,
    expected: BigFraction,
    absolute: BigFraction,
    relative: BigFraction,
): BigFraction? {
    val miss = (result - expected).magnitude()
    return miss.takeIf { it <= absolute || it <= relative * (result.magnitude() + expected.magnitude()) }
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
