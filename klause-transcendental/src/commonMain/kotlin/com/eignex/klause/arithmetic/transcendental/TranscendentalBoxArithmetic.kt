package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactBoxArithmetic
import com.eignex.klause.arithmetic.nonlinear.ExactLinearCut
import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.klause.arithmetic.nonlinear.anchorOrMidpoint
import com.eignex.klause.arithmetic.nonlinear.exactBoundedLine
import com.eignex.klause.arithmetic.nonlinear.fitsExactLp
import com.eignex.klause.arithmetic.nonlinear.roundOutward
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.numbers.BigFraction

private val HALF = BigFraction.of(1L, 2L)

// Certified rational boxes with Taylor-series enclosures for transcendental operators.
internal class TranscendentalBoxArithmetic(
    private val transcendental: TranscendentalArithmetic,
    terms: Int,
) : ExactBoxArithmetic(transcendental, terms) {
    override val pi: ExactBox by lazy(LazyThreadSafetyMode.NONE) {
        ExactBox.fromEnclosure(transcendental.pi(terms))
    }
    override val halfPi: ExactBox by lazy(LazyThreadSafetyMode.NONE) {
        multiply(pi, ExactBox.point(HALF))
    }

    override fun exp(box: ExactBox): ExactBox =
        increasing(box, infimum = BigFraction.ZERO) { transcendental.exp(RationalEnclosure.point(it), terms) }

    override fun log(box: ExactBox): ExactBox = transcendental.exactLogBox(box, terms)

    override fun logistic(box: ExactBox): ExactBox =
        increasing(box, BigFraction.ZERO, BigFraction.ONE) {
            transcendental.logistic(RationalEnclosure.point(it), terms)
        }

    override fun logisticInverse(image: ExactBox): ExactBox = transcendental.exactLogisticInverse(image, terms)

    override fun sinh(box: ExactBox): ExactBox = increasing(box) { transcendental.exactSinhPoint(it, terms) }

    override fun cosh(box: ExactBox): ExactBox =
        increasing(box.magnitude()) { transcendental.exactCoshPoint(it, terms) }

    override fun tanh(box: ExactBox): ExactBox =
        increasing(box, BigFraction.MINUS_ONE, BigFraction.ONE) { transcendental.exactTanhPoint(it, terms) }

    override fun asinh(box: ExactBox): ExactBox = increasing(box) { transcendental.exactAsinhPoint(it, terms) }

    override fun acosh(box: ExactBox): ExactBox = transcendental.exactAcoshBox(box, terms)

    override fun atanh(box: ExactBox): ExactBox = transcendental.exactAtanhBox(box, terms)

    override fun circular(function: CircularFunction, box: ExactBox): ExactBox {
        if (box.isEmpty) return ExactBox.EMPTY
        fun over(whole: ExactBox, image: (RationalEnclosure) -> RationalEnclosure): ExactBox =
            box.toEnclosure()?.let { ExactBox.fromEnclosure(image(it)) } ?: whole
        return when (function) {
            CircularFunction.SIN -> over(ExactBox.UNIT) { transcendental.sin(it, terms) }
            CircularFunction.COS -> over(ExactBox.UNIT) { transcendental.cos(it, terms) }
            CircularFunction.TAN -> transcendental.exactTanBox(box, terms)
            CircularFunction.ASIN -> over(halfPi.hull(halfPi.negate())) { transcendental.asin(it, terms) }
            CircularFunction.ACOS -> over(ExactBox.ZERO.hull(pi)) { transcendental.acos(it, terms) }
            CircularFunction.ATAN -> {
                // The limit is needed only on an open side; a bounded box skips the series for pi.
                val limit = if (box.isBounded) null else halfPi.upper
                increasing(box, limit?.negated(), limit) {
                    transcendental.atan(RationalEnclosure.point(it), terms)
                }
            }
        }
    }

    override fun atan2(op: NonlinearOperator.Atan2, ordinate: ExactBox, abscissa: ExactBox): ExactBox =
        transcendental.exactAtan2Box(ordinate, abscissa, terms)

    override fun expCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> {
        val tangentAtZero = cut(intArrayOf(0), intArrayOf(1), -1, -1)
        if (!box.isBounded) return listOfNotNull(tangentAtZero, anchor?.let(::unboundedExpTangent))
        return relaxationCuts(box, anchor, tangentAtZero) { domain, at -> expRelaxation(domain, at, terms) }
    }

    override fun logCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> {
        val tangentAtOne = cut(intArrayOf(0), intArrayOf(-1), 1, -1)
        if (!box.isBounded || !box.isPositive) {
            return listOfNotNull(tangentAtOne, anchor?.takeIf { it.signum() > 0 }?.let(::unboundedLogTangent))
        }
        return relaxationCuts(box, anchor, tangentAtOne) { domain, at -> logRelaxation(domain, at, terms) }
    }

    override fun waveCuts(function: CircularFunction, box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> =
        relaxationCuts(box, anchor) { domain, at ->
            trigRelaxation(domain, at, terms, cosine = function == CircularFunction.COS)
        }

    override fun atanCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> =
        relaxationCuts(box, anchor) { domain, at -> atanRelaxation(domain, at, terms) }

    private inline fun relaxationCuts(
        box: ExactBox,
        anchor: BigFraction?,
        first: ExactLinearCut? = null,
        relax: TranscendentalArithmetic.(RationalEnclosure, BigFraction) -> TranscendentalRelaxation,
    ): List<ExactLinearCut> {
        val domain = box.toEnclosure()?.takeUnless { it.isPoint } ?: return listOfNotNull(first)
        val relaxation = transcendental.relax(domain, transcendental.anchorOrMidpoint(domain, anchor))
        return listOfNotNull(
            first,
            transcendental.exactBoundedLine(domain, relaxation.lowerSlope, relaxation.lowerIntercept, upper = false),
            transcendental.exactBoundedLine(domain, relaxation.upperSlope, relaxation.upperIntercept, upper = true),
        )
    }

    private fun unboundedExpTangent(anchor: BigFraction): ExactLinearCut? {
        val rounded = transcendental.roundOutward(anchor, upper = false)
        val rawSlope = transcendental.exp(RationalEnclosure.point(rounded), terms).lower
        val slope = transcendental.roundOutward(rawSlope, upper = true)
        if (slope.signum() <= 0 || !slope.fitsExactLp()) return null
        val atSlope = transcendental.log(RationalEnclosure.point(slope), terms)
        val rawIntercept = transcendental.multiply(slope, transcendental.add(BigFraction.ONE, atSlope.upper.negated()))
        val intercept = transcendental.roundOutward(rawIntercept, upper = false)
        if (!intercept.fitsExactLp()) return null
        return ExactLinearCut(intArrayOf(0), listOf(slope), BigFraction.MINUS_ONE, intercept.negated())
    }

    private fun unboundedLogTangent(anchor: BigFraction): ExactLinearCut? {
        val rounded = transcendental.roundOutward(anchor, upper = true)
        val slope = transcendental.divide(BigFraction.ONE, rounded)
        val value = transcendental.log(RationalEnclosure.point(rounded), terms).upper
        val intercept = transcendental.roundOutward(transcendental.add(value, BigFraction.MINUS_ONE), upper = true)
        if (!slope.fitsExactLp() || !intercept.fitsExactLp()) return null
        return ExactLinearCut(intArrayOf(0), listOf(slope.negated()), BigFraction.ONE, intercept)
    }
}
