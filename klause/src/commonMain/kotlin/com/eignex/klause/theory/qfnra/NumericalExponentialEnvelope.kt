package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.arithmetic.transcendental.numericalLogarithmEndpoint
import com.eignex.klause.ir.QuadraticSourceDefinition.Exponential
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.NumericalEnvelopeInterval
import com.eignex.klause.lp.relaxation.NumericalEnvelopeRow
import kotlin.math.nextDown
import kotlin.math.nextUp

internal fun Exponential.appendEnvelope(
    bounds: MutableList<NumericalEnvelopeInterval>,
    rows: MutableList<NumericalEnvelopeRow>,
    step: () -> Unit,
) {
    val imageBox = bounds[result]
    if (imageBox.upper <= 0.0) {
        rows += EXPONENTIAL_DOMAIN_CONFLICT
        return
    }
    val argumentBox = bounds[argument].intersect(NumericalEnvelopeInterval(
        numericalLogarithmEndpoint(imageBox.lower, upper = false, step) ?: Double.NEGATIVE_INFINITY,
        numericalLogarithmEndpoint(imageBox.upper, upper = true, step) ?: Double.POSITIVE_INFINITY,
    ))
    if (argumentBox.lower > argumentBox.upper) {
        rows += EXPONENTIAL_DOMAIN_CONFLICT
        return
    }
    bounds[argument] = argumentBox
    val left = argumentBox.lower
    val right = argumentBox.upper
    val atLeft = if (left.isFinite()) numericalExponential(left, step) else null
    val atRight = when {
        argumentBox.fixed -> atLeft
        right.isFinite() -> numericalExponential(right, step)
        else -> null
    }
    val lower = atLeft?.lower ?: 0.0
    val upper = atRight?.upper ?: Double.POSITIVE_INFINITY
    bounds[result] = imageBox.intersect(NumericalEnvelopeInterval(lower, upper))
    if (bounds[result].lower == 0.0) {
        rows += NumericalEnvelopeRow(intArrayOf(result), doubleArrayOf(1.0), Relation.GE, 0.0, strict = true)
    }
    if (argumentBox.fixed) return

    rows += exponentialTangent(0.0, 1.0) ?: error("unit exponential tangent must be finite")
    if (atLeft != null && left != 0.0) exponentialTangent(left, atLeft.lower)?.let(rows::add)
    if (atRight != null && right != 0.0) exponentialTangent(right, atRight.lower)?.let(rows::add)
    val upperLeft = atLeft?.upper ?: return
    val upperRight = atRight?.upper ?: return
    if (!upperLeft.isFinite() || !upperRight.isFinite()) return
    val slope = (upperRight - upperLeft) / (right - left)
    if (!slope.isFinite()) return
    // Convexity bounds exp(x) - slope*x by its endpoint values for any rounded slope.
    val rhs = maxOf(upperIntercept(left, upperLeft, slope), upperIntercept(right, upperRight, slope))
    if (rhs.isFinite()) rows += NumericalEnvelopeRow(intArrayOf(argument, result),
        doubleArrayOf(-slope, 1.0), Relation.LE, rhs)
}

internal fun Exponential.refineExponential(point: DoubleArray, step: () -> Unit): NumericalEnvelopeRow? {
    val at = point[argument]
    val row = exponentialTangent(at, numericalExponential(at, step).lower) ?: return null
    return row.takeIf { it.coefficients[0] * at - point[result] > it.rhs }
}

internal val EXPONENTIAL_DOMAIN_CONFLICT = NumericalEnvelopeRow(intArrayOf(), doubleArrayOf(), Relation.GE, 1.0)

private fun Exponential.exponentialTangent(at: Double, slope: Double): NumericalEnvelopeRow? {
    if (slope == 0.0) return null
    // A lower slope bounds the true tangent on its positive half and is nonpositive elsewhere.
    val rhs = if (at == 0.0) -slope else (slope * (at - 1.0).nextUp()).nextUp()
    return if (rhs.isFinite()) NumericalEnvelopeRow(intArrayOf(argument, result),
        doubleArrayOf(slope, -1.0), Relation.LE, rhs) else null
}

private fun upperIntercept(at: Double, value: Double, slope: Double): Double =
    (value - (slope * at).nextDown()).nextUp()
