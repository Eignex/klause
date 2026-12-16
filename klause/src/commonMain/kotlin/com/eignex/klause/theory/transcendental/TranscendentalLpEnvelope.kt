package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalRelaxation
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.arithmetic.transcendental.atanRelaxation
import com.eignex.klause.arithmetic.transcendental.expRelaxation
import com.eignex.klause.arithmetic.transcendental.logRelaxation
import com.eignex.klause.arithmetic.transcendental.trigRelaxation
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lp.relaxation.EnvelopeInterval
import com.eignex.klause.lp.relaxation.envelopeRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

private const val ENCLOSURE_TERMS = 8
private val dyadicScale = BigFraction.ofLong(1L shl 32)

internal class TranscendentalLpEnvelope(
    private val application: TranscendentalApplication,
    private val arithmetic: TranscendentalArithmetic,
    interval: EnvelopeInterval,
    private val positive: Boolean,
) {
    private val function = application.function
    private val unitDomain = function == TranscendentalFunction.ASIN || function == TranscendentalFunction.ACOS
    private val lo = interval.lower
    private val hi = interval.upper
    private val box = if (lo != null && hi != null && lo <= hi) RationalEnclosure(lo, hi) else null

    fun fixedRange(): EnvelopeInterval? {
        val argument = box?.takeIf { it.isPoint } ?: return null
        if (!defined(argument.lower)) return null
        val range = evaluate(argument)
        val lower = round(range.lower, upper = false).takeIf { it.fitsLp() }
        val upper = round(range.upper, upper = true).takeIf { it.fitsLp() }
        return if (lower != null || upper != null) EnvelopeInterval(lower, upper) else null
    }

    fun refine(point: List<BigFraction>): TranscendentalCut {
        val x = point[application.argument]
        val y = point[application.result]
        val log = function == TranscendentalFunction.LOG
        if (!defined(x)) return TranscendentalCut(emptyList(), null)
        val domain = box?.takeIf { defined(it.lower) && defined(it.upper) }
        if (!application.requiresDefinedness && ((log && !positive) || (unitDomain && domain == null))) {
            return TranscendentalCut(emptyList(), null, needsBounds = true)
        }
        val rows = ArrayList<ExactRationalInequality>()
        fun addLine(slope: BigFraction, intercept: BigFraction, upper: Boolean): Boolean {
            if (!slope.fitsLp() || !intercept.fitsLp()) return false
            val value = arithmetic.add(arithmetic.multiply(slope, x), intercept)
            if (if (upper) y <= value else y >= value) return false
            val sign = if (upper) BigFraction.ONE else BigFraction.MINUS_ONE
            rows += envelopeRow(listOf(
                application.argument to if (upper) slope.negated() else slope,
                application.result to sign,
            ), if (upper) intercept else intercept.negated())
            return true
        }

        fun addBoundedLine(slope: BigFraction, intercept: BigFraction, upper: Boolean, domain: RationalEnclosure) {
            val rounded = try {
                val roundedSlope = round(slope, upper = false)
                val delta = arithmetic.add(slope, roundedSlope.negated())
                val endpoint = if (upper) domain.upper else domain.lower
                // Rounding the slope down keeps an outward line when the intercept is offset at this endpoint.
                val shifted = arithmetic.add(intercept, arithmetic.multiply(delta, endpoint))
                addLine(roundedSlope, round(shifted, upper), upper)
            } catch (_: TranscendentalResourceLimit) {
                false
            }
            if (!rounded) addLine(slope, intercept, upper)
        }

        if (function == TranscendentalFunction.EXP) addLine(BigFraction.ONE, BigFraction.ONE, upper = false)
        if (log) addLine(BigFraction.ONE, BigFraction.MINUS_ONE, upper = true)
        if (rows.isNotEmpty()) return TranscendentalCut(rows, null)
        val atPoint = evaluate(RationalEnclosure.point(x))
        if (atPoint.contains(y)) return TranscendentalCut(emptyList(), null)
        if (domain != null) {
            val range = if (domain.isPoint) atPoint else evaluate(domain)
            addLine(BigFraction.ZERO, round(range.lower, upper = false), upper = false)
            addLine(BigFraction.ZERO, round(range.upper, upper = true), upper = true)
            if (!domain.isPoint) {
                val rounded = round(x, upper = false)
                val anchor = if (rounded < domain.lower) domain.lower else rounded
                lines(domain, anchor)?.let { line ->
                    addBoundedLine(line.lowerSlope, line.lowerIntercept, upper = false, domain)
                    addBoundedLine(line.upperSlope, line.upperIntercept, upper = true, domain)
                }
            }
        } else if (function == TranscendentalFunction.EXP || log) {
            addMonotoneLines(x) { slope, intercept, upper -> addLine(slope, intercept, upper) }
        } else if (function == TranscendentalFunction.LOGISTIC) {
            lo?.let { addLine(BigFraction.ZERO, round(evaluate(RationalEnclosure.point(it)).lower, false), false) }
            hi?.let { addLine(BigFraction.ZERO, round(evaluate(RationalEnclosure.point(it)).upper, true), true) }
        }
        return TranscendentalCut(rows, box?.takeUnless { it.isPoint }?.let {
            application.argument to arithmetic.divide(arithmetic.add(it.lower, it.upper), BigFraction.ofLong(2))
        }, needsBounds = lo == null || hi == null)
    }

    private fun addMonotoneLines(x: BigFraction, add: (BigFraction, BigFraction, Boolean) -> Unit) {
        val log = function == TranscendentalFunction.LOG
        lo?.takeIf { !log || it.signum() > 0 }?.let {
            add(BigFraction.ZERO, round(evaluate(RationalEnclosure.point(it)).lower, upper = false), false)
        }
        hi?.takeIf { !log || it.signum() > 0 }?.let {
            add(BigFraction.ZERO, round(evaluate(RationalEnclosure.point(it)).upper, upper = true), true)
        }
        val anchor = round(x, upper = log)
        if (log) {
            val ymax = evaluate(RationalEnclosure.point(anchor)).upper
            add(arithmetic.divide(BigFraction.ONE, anchor),
                arithmetic.add(round(ymax, upper = true), BigFraction.MINUS_ONE), true)
        } else {
            // The tangent with positive rational slope m touches exp at log(m).
            val slope = round(evaluate(RationalEnclosure.point(anchor)).lower, upper = true)
            val atSlope = arithmetic.log(RationalEnclosure.point(slope), ENCLOSURE_TERMS)
            add(slope, round(arithmetic.multiply(slope, arithmetic.add(BigFraction.ONE, atSlope.upper.negated())),
                upper = false), false)
        }
    }

    private fun lines(domain: RationalEnclosure, anchor: BigFraction): TranscendentalRelaxation? =
        when (function) {
            TranscendentalFunction.EXP -> arithmetic.expRelaxation(domain, anchor, ENCLOSURE_TERMS)
            TranscendentalFunction.LOG -> arithmetic.logRelaxation(domain, anchor, ENCLOSURE_TERMS)
            TranscendentalFunction.SIN -> arithmetic.trigRelaxation(domain, anchor, ENCLOSURE_TERMS, cosine = false)
            TranscendentalFunction.COS -> arithmetic.trigRelaxation(domain, anchor, ENCLOSURE_TERMS, cosine = true)
            TranscendentalFunction.ATAN -> arithmetic.atanRelaxation(domain, anchor, ENCLOSURE_TERMS)
            TranscendentalFunction.ASIN, TranscendentalFunction.ACOS, TranscendentalFunction.LOGISTIC -> null
        }

    private fun evaluate(box: RationalEnclosure): RationalEnclosure = when (function) {
        TranscendentalFunction.EXP -> arithmetic.exp(box, ENCLOSURE_TERMS)
        TranscendentalFunction.LOG -> arithmetic.log(box, ENCLOSURE_TERMS)
        TranscendentalFunction.SIN -> arithmetic.sin(box, ENCLOSURE_TERMS)
        TranscendentalFunction.COS -> arithmetic.cos(box, ENCLOSURE_TERMS)
        TranscendentalFunction.ATAN -> arithmetic.atan(box, ENCLOSURE_TERMS)
        TranscendentalFunction.ASIN -> arithmetic.asin(box, ENCLOSURE_TERMS)
        TranscendentalFunction.ACOS -> arithmetic.acos(box, ENCLOSURE_TERMS)
        TranscendentalFunction.LOGISTIC -> arithmetic.logistic(box, ENCLOSURE_TERMS)
    }

    private fun defined(argument: BigFraction): Boolean = when {
        function == TranscendentalFunction.LOG -> argument.signum() > 0
        unitDomain -> RationalEnclosure.UNIT.contains(argument)
        else -> true
    }

    private fun round(value: BigFraction, upper: Boolean): BigFraction {
        val scaled = arithmetic.multiply(if (upper) value else value.negated(), dyadicScale)
        val rounded = BigFraction.of(scaled.ceilInteger(), BIG_ONE)
        return arithmetic.divide(if (upper) rounded else rounded.negated(), dyadicScale)
    }

    private fun BigFraction.fitsLp(): Boolean = num.magnitudeBitLength() <= 4096 &&
        den.magnitudeBitLength() <= 4096
}

internal class TranscendentalCut(
    val rows: List<ExactRationalInequality>,
    val split: Pair<Int, BigFraction>?,
    val needsBounds: Boolean = false,
)
