package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun scalarWork(left: BigFraction, right: BigFraction): Long =
    1L + (left.maxBitLength().toLong() + right.maxBitLength().toLong()) / Long.SIZE_BITS

@InternalKlauseApi
fun mixedIntegerRounding(
    row: SourceInequality, bounds: List<SourceInequality>, cancellation: ExecutionControl,
    onArithmetic: (BigFraction, BigFraction) -> Unit = { _, _ -> },
): SourceInequality? {
    fun arithmetic(left: BigFraction, right: BigFraction): Boolean {
        onArithmetic(left, right)
        return !cancellation.stoppedAfter(scalarWork(left, right))
    }

    val coefficients = row.coefficients
    for (value in coefficients.values) {
        if (cancellation.stoppedAfter()) return null
    }
    if (coefficients.none { it.key.kind == SourceCoordinate.Kind.Integer } ||
        coefficients.any { (id, value) ->
            id.kind == SourceCoordinate.Kind.Boolean ||
                (id.kind == SourceCoordinate.Kind.Integer && !value.isInteger)
        }) return null
    val sides = linkedMapOf<SourceCoordinate, Pair<BigFraction, Boolean>>()
    var shifted = row.rhs
    for (bound in bounds) {
        if (cancellation.stoppedAfter()) return null
        val (id, coefficient) = bound.coefficients.entries.singleOrNull() ?: return null
        if (id.kind != SourceCoordinate.Kind.Real || id !in coefficients || id in sides) return null
        if (!arithmetic(BigFraction.ONE, coefficient)) return null
        val reciprocal = coefficient.reciprocal()
        if (!arithmetic(bound.rhs, reciprocal)) return null
        val endpoint = bound.rhs * reciprocal
        sides[id] = endpoint to (coefficient > BigFraction.ZERO)
        // A zero endpoint contributes nothing to the shifted row, but still binds the continuous term.
        if (!endpoint.isZero) {
            val weight = coefficients.getValue(id)
            if (!arithmetic(weight, endpoint)) return null
            val contribution = weight * endpoint
            if (!arithmetic(shifted, contribution)) return null
            shifted -= contribution
        }
    }
    if (sides.isEmpty() || coefficients.keys.any { it.kind == SourceCoordinate.Kind.Real && it !in sides }) {
        return null
    }
    if (!arithmetic(shifted, BigFraction.ONE)) return null
    val floor = shifted.floor()
    if (!arithmetic(shifted, floor)) return null
    val fraction = shifted - floor
    if (fraction.isZero) return null
    if (!arithmetic(BigFraction.ONE, fraction)) return null
    val complement = BigFraction.ONE - fraction
    if (!arithmetic(BigFraction.ONE, complement)) return null
    val residualScale = complement.reciprocal()
    val result = coefficients.toMutableMap()
    var rhs = floor
    // After shifting, t - s <= floor(b) + f with integral t and s >= 0 implies
    // t - s / (1 - f) <= floor(b); positive continuous terms can be discarded.
    for ((id, side) in sides) {
        if (cancellation.stoppedAfter()) return null
        val value = coefficients.getValue(id)
        val negative = if (side.second) value > BigFraction.ZERO else value < BigFraction.ZERO
        val rounded = if (negative) {
            if (!arithmetic(value, residualScale)) return null
            value * residualScale
        } else BigFraction.ZERO
        result[id] = rounded
        if (!rounded.isZero && !side.first.isZero) {
            if (!arithmetic(rounded, side.first)) return null
            val contribution = rounded * side.first
            if (!arithmetic(rhs, contribution)) return null
            rhs += contribution
        }
    }
    return SourceInequality(result, rhs)
}
