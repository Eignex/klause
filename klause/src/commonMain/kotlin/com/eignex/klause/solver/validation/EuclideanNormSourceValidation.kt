package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun SourceEuclideanNorm.violation(
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stop: ExecutionControl,
): BigFraction? {
    val value = values[result]
    var sumOfSquares = BigFraction.ZERO
    var largest = BigFraction.ZERO
    for (input in inputs) {
        stop.charge(1L)
        if (stop()) return null
        val coordinate = values[input]
        sumOfSquares += coordinate.squared()
        val magnitude = coordinate.magnitude()
        if (magnitude > largest) largest = magnitude
    }
    val squaredResult = value.squared()
    if (value.signum() >= 0 && squaredResult == sumOfSquares) return BigFraction.ZERO
    val lower = if (value > absolute) value - absolute else BigFraction.ZERO
    val upper = value + absolute
    val withinAbsolute = upper.signum() >= 0 && sumOfSquares >= lower.squared() && sumOfSquares <= upper.squared()
    if (!withinAbsolute && !withinRelative(value, squaredResult, sumOfSquares, relative)) return null

    // The norm is at least the largest absolute coordinate.
    val missUpper = when {
        largest.isZero -> value.magnitude()
        value.signum() < 0 -> sumOfSquares * largest.reciprocal() - value
        else -> (squaredResult - sumOfSquares).magnitude() * (value + largest).reciprocal()
    }
    return if (withinAbsolute && absolute < missUpper) absolute else missUpper
}

internal fun SourceEuclideanNorm.permitsRecession(
    direction: List<BigFraction>,
    tolerance: SourceTolerance?,
    stop: ExecutionControl,
): Boolean {
    if (tolerance != null && tolerance.relative >= SemanticRational.ONE) return true
    if (!direction[result].isZero) return false
    for (input in inputs) {
        stop.charge(1L)
        if (stop() || !direction[input].isZero) return false
    }
    return true
}

private fun withinRelative(
    value: BigFraction,
    squaredResult: BigFraction,
    sumOfSquares: BigFraction,
    relative: BigFraction,
): Boolean {
    if (relative >= BigFraction.ONE) return true
    if (value.signum() < 0) return false
    val minus = (BigFraction.ONE - relative).squared()
    val plus = (BigFraction.ONE + relative).squared()
    return minus * squaredResult <= plus * sumOfSquares && minus * sumOfSquares <= plus * squaredResult
}

private fun BigFraction.squared(): BigFraction = this * this

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this
