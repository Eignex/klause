package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.arithmetic.transcendental.atan2Image
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.ir.QuadraticSourceDefinition.Atan2
import com.eignex.klause.ir.QuadraticSourceDefinition.Circular
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.NumericalEnvelopeInterval
import com.eignex.klause.lp.relaxation.NumericalEnvelopeRow
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

internal enum class StrictZeroSide { NEGATIVE, POSITIVE, CONFLICT }

internal fun Atan2.appendEnvelope(
    bounds: MutableList<NumericalEnvelopeInterval>,
    rows: MutableList<NumericalEnvelopeRow>,
    strictSides: Map<Int, StrictZeroSide>,
    step: () -> Unit,
) {
    val ordinateSide = strictSides[ordinate]
    val abscissaSide = strictSides[abscissa]
    val y = bounds[ordinate].onSide(ordinateSide)
    val x = bounds[abscissa].onSide(abscissaSide)
    if (y == null || x == null || y.lower > y.upper || x.lower > x.upper) {
        rows += NUMERICAL_DOMAIN_CONFLICT
        return
    }
    fun zeroSign(column: Int?): Boolean? = if (column == null) false else bounds[column].let {
        if (it.lower > 0.5) true else if (it.upper < 0.5) false else null
    }
    val image = atan2Image(
        y.lower, y.upper, x.lower, x.upper, zeroSign(negativeZeroOrdinate), zeroSign(negativeZeroAbscissa),
        ordinateIncludesZero = ordinateSide == null, abscissaIncludesZero = abscissaSide == null, step = step,
    )
    val narrowed = bounds[result].intersect(NumericalEnvelopeInterval(image.lo, image.hi))
    if (narrowed.lower > narrowed.upper) rows += NUMERICAL_DOMAIN_CONFLICT else bounds[result] = narrowed
}

private fun NumericalEnvelopeInterval.onSide(side: StrictZeroSide?): NumericalEnvelopeInterval? = when (side) {
    StrictZeroSide.NEGATIVE -> if (lower >= 0.0) null else copy(upper = minOf(upper, 0.0))
    StrictZeroSide.POSITIVE -> if (upper <= 0.0) null else copy(lower = maxOf(lower, 0.0))
    StrictZeroSide.CONFLICT -> null
    null -> this
}

internal fun Circular.appendEnvelope(
    bounds: MutableList<NumericalEnvelopeInterval>,
    rows: MutableList<NumericalEnvelopeRow>,
    step: () -> Unit,
) {
    val before = bounds[argument]
    val box = if (function == CircularFunction.ASIN || function == CircularFunction.ACOS) {
        before.intersect(NumericalEnvelopeInterval(-1.0, 1.0))
    } else before
    if (box.lower > box.upper) {
        rows += NUMERICAL_DOMAIN_CONFLICT
        return
    }
    bounds[argument] = box
    val image = circularImage(function, box.lower, box.upper, step) ?: return
    val resultBox = bounds[result].intersect(NumericalEnvelopeInterval(image.lo, image.hi))
    if (resultBox.lower > resultBox.upper) {
        rows += NUMERICAL_DOMAIN_CONFLICT
        return
    }
    bounds[result] = resultBox
    if (box.bounded && !box.fixed) appendWaveStrip(box, rows, step)
}

private fun Circular.appendWaveStrip(
    box: NumericalEnvelopeInterval,
    rows: MutableList<NumericalEnvelopeRow>,
    step: () -> Unit,
) {
    val wave = when (function) {
        CircularFunction.SIN -> CircularFunction.COS
        CircularFunction.COS -> CircularFunction.SIN
        else -> return
    }
    val waveImage = checkNotNull(circularImage(wave, box.lower, box.upper, step))
    val lowerDerivative = if (function == CircularFunction.SIN) waveImage.lo else -waveImage.hi
    val upperDerivative = if (function == CircularFunction.SIN) waveImage.hi else -waveImage.lo
    val slope = lowerDerivative * 0.5 + upperDerivative * 0.5
    if (slope == 0.0) return
    val anchor = (box.lower * 0.5 + box.upper * 0.5).coerceIn(box.lower, box.upper)
    val distance = maxOf(anchor - box.lower, box.upper - anchor).nextUp()
    val slopeError = maxOf(abs(lowerDerivative - slope), abs(upperDerivative - slope)).nextUp()
    // The mean value theorem bounds the residual from the chosen affine slope across the whole box.
    val error = (distance * slopeError).nextUp()
    val atAnchor = checkNotNull(circularImage(function, anchor, anchor, step))
    val offset = slope * anchor
    val lower = ((atAnchor.lo - offset.nextUp()).nextDown() - error).nextDown()
    val upper = ((atAnchor.hi - offset.nextDown()).nextUp() + error).nextUp()
    val columns = intArrayOf(argument, result)
    val coefficients = doubleArrayOf(-slope, 1.0)
    if (lower.isFinite()) rows += NumericalEnvelopeRow(columns, coefficients, Relation.GE, lower)
    if (upper.isFinite()) rows += NumericalEnvelopeRow(columns, coefficients, Relation.LE, upper)
}
