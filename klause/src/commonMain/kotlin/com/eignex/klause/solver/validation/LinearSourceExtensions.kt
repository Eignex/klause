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
        val missed = when (extension) {
            is LinearSourceExtension.OrderedSet -> {
                val miss = extension.requiredZeroSlack({ values[it].magnitude() }, stopped) ?: return null
                if (miss > absolute) return null
                miss
            }

            is LinearSourceExtension.SemiRange -> extension.violation(values[extension.column], absolute, relative)
                ?: return null
        }
        if (missed > violation) violation = missed
    }
    return violation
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
private fun LinearSourceExtension.OrderedSet.requiredZeroSlack(
    magnitudeAt: (Int) -> BigFraction,
    stopped: () -> Boolean,
): BigFraction? {
    var largest = BigFraction.ZERO
    var second = BigFraction.ZERO
    var third = BigFraction.ZERO
    var firstPosition = -1
    var secondPosition = -1
    for ((position, column) in columns.withIndex()) {
        if (stopped()) return null
        val magnitude = magnitudeAt(column)
        when {
            magnitude > largest -> {
                third = second
                second = largest
                secondPosition = firstPosition
                largest = magnitude
                firstPosition = position
            }

            magnitude > second -> {
                third = second
                second = magnitude
                secondPosition = position
            }

            magnitude > third -> third = magnitude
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
    val zeroSlack = semantics.effective.feasibilityTolerance?.absolute?.fraction() ?: BigFraction.ZERO
    fun stopped(): Boolean {
        stop.charge(1L)
        return stop()
    }
    return extensions.all { extension ->
        if (stopped()) return false
        when (extension) {
            is LinearSourceExtension.OrderedSet -> {
                val miss = extension.requiredZeroSlack({ column ->
                    if (direction[column].isZero && base[column].magnitude() <= zeroSlack) BigFraction.ZERO
                    else BigFraction.ONE
                }, ::stopped)
                miss?.isZero == true
            }

            is LinearSourceExtension.SemiRange -> when (direction[extension.column].signum()) {
                -1 -> extension.lower == null
                1 -> extension.upper == null
                else -> true
            }
        }
    }
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
private fun BigFraction.magnitude(): BigFraction = if (this < BigFraction.ZERO) negated() else this
private fun BigFraction.positivePart(): BigFraction = if (this < BigFraction.ZERO) BigFraction.ZERO else this
