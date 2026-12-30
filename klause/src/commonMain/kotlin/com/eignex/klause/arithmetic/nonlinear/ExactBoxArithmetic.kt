package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalRelaxation
import com.eignex.klause.arithmetic.transcendental.atanRelaxation
import com.eignex.klause.arithmetic.transcendental.expRelaxation
import com.eignex.klause.arithmetic.transcendental.logRelaxation
import com.eignex.klause.arithmetic.transcendental.trigRelaxation
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.util.CircularFunction
import com.eignex.util.numbers.BigFraction

private val HALF = BigFraction.of(1L, 2L)
private val TWO = BigFraction.ofLong(2L)

// Certified rational boxes. Its enclosures of transcendental values hold `terms` series terms.
internal class ExactBoxArithmetic(private val arithmetic: TranscendentalArithmetic, private val terms: Int) :
    BoxArithmetic<BigFraction, ExactBox, ExactLinearCut>() {
    override val empty: ExactBox get() = ExactBox.EMPTY
    override val entire: ExactBox get() = ExactBox.ENTIRE
    override val zero: ExactBox get() = ExactBox.ZERO
    override val one: ExactBox get() = ExactBox.ONE
    override val unit: ExactBox get() = ExactBox.UNIT
    override val nonnegative: ExactBox get() = ExactBox.NONNEGATIVE
    override val pi: ExactBox by lazy(LazyThreadSafetyMode.NONE) { ExactBox.fromEnclosure(arithmetic.pi(terms)) }
    override val halfPi: ExactBox by lazy(LazyThreadSafetyMode.NONE) {
        multiply(pi, ExactBox.point(HALF))
    }

    override fun step() = arithmetic.step()
    override fun point(value: BigFraction): ExactBox = ExactBox.point(value)
    override fun constant(value: BigFraction): ExactBox = ExactBox.point(value)
    override fun pointValue(box: ExactBox): BigFraction? = if (box.isPoint) box.lower else null

    override fun anchorOrMidpoint(box: ExactBox, anchor: BigFraction?): BigFraction =
        arithmetic.anchorOrMidpoint(checkNotNull(box.toEnclosure()), anchor)

    override fun add(a: ExactBox, b: ExactBox): ExactBox = arithmetic.exactBoxAdd(a, b)
    override fun multiply(a: ExactBox, b: ExactBox): ExactBox = arithmetic.exactBoxMul(a, b)
    override fun square(box: ExactBox): ExactBox = arithmetic.exactBoxSquare(box)
    override fun reciprocal(box: ExactBox): ExactBox = arithmetic.exactReciprocalBox(box)
    override fun quotient(numerator: ExactBox, denominator: ExactBox): ExactBox =
        arithmetic.exactQuotientBox(numerator, denominator)
    override fun sqrt(box: ExactBox): ExactBox = arithmetic.exactSqrtBox(box, terms)

    override fun increasingPower(box: ExactBox, exponent: Int): ExactBox =
        increasing(box) { arithmetic.power(RationalEnclosure.point(it), exponent) }

    override fun root(box: ExactBox, degree: Int): ExactBox =
        increasing(box) { arithmetic.exactPositiveNthRootPoint(it, degree, terms) }

    override fun integers(box: ExactBox, odd: Boolean): ExactBox {
        if (box.isEmpty) return ExactBox.EMPTY
        val shift = if (odd) BigFraction.ONE else BigFraction.ZERO
        val lower = box.lower?.let { ((it - shift) * HALF).ceil() * TWO + shift }
        val upper = box.upper?.let { ((it - shift) * HALF).floor() * TWO + shift }
        return ExactBox(lower, upper).let { if (it.isEmpty) ExactBox.EMPTY else it }
    }

    override fun exp(box: ExactBox): ExactBox =
        increasing(box, infimum = BigFraction.ZERO) { arithmetic.exp(RationalEnclosure.point(it), terms) }

    override fun log(box: ExactBox): ExactBox = arithmetic.exactLogBox(box, terms)

    override fun logistic(box: ExactBox): ExactBox =
        increasing(box, BigFraction.ZERO, BigFraction.ONE) { arithmetic.logistic(RationalEnclosure.point(it), terms) }

    override fun logisticInverse(image: ExactBox): ExactBox = arithmetic.exactLogisticInverse(image, terms)
    override fun sinh(box: ExactBox): ExactBox = increasing(box) { arithmetic.exactSinhPoint(it, terms) }
    override fun cosh(box: ExactBox): ExactBox =
        increasing(box.magnitude()) { arithmetic.exactCoshPoint(it, terms) }

    override fun tanh(box: ExactBox): ExactBox =
        increasing(box, BigFraction.MINUS_ONE, BigFraction.ONE) { arithmetic.exactTanhPoint(it, terms) }

    override fun asinh(box: ExactBox): ExactBox = increasing(box) { arithmetic.exactAsinhPoint(it, terms) }
    override fun acosh(box: ExactBox): ExactBox = arithmetic.exactAcoshBox(box, terms)
    override fun atanh(box: ExactBox): ExactBox = arithmetic.exactAtanhBox(box, terms)

    override fun circular(function: CircularFunction, box: ExactBox): ExactBox {
        if (box.isEmpty) return ExactBox.EMPTY
        fun over(whole: ExactBox, image: (RationalEnclosure) -> RationalEnclosure): ExactBox =
            box.toEnclosure()?.let { ExactBox.fromEnclosure(image(it)) } ?: whole
        return when (function) {
            CircularFunction.SIN -> over(ExactBox.UNIT) { arithmetic.sin(it, terms) }
            CircularFunction.COS -> over(ExactBox.UNIT) { arithmetic.cos(it, terms) }
            CircularFunction.TAN -> arithmetic.exactTanBox(box, terms)
            CircularFunction.ASIN -> over(halfPi.hull(halfPi.negate())) { arithmetic.asin(it, terms) }
            CircularFunction.ACOS -> over(ExactBox.ZERO.hull(pi)) { arithmetic.acos(it, terms) }
            CircularFunction.ATAN -> {
                // The limit is needed only on an open side; a bounded box skips the series for pi.
                val limit = if (box.isBounded) null else halfPi.upper
                increasing(box, limit?.negated(), limit) { arithmetic.atan(RationalEnclosure.point(it), terms) }
            }
        }
    }

    override fun atan2(op: NonlinearOperator.Atan2, ordinate: ExactBox, abscissa: ExactBox): ExactBox =
        arithmetic.exactAtan2Box(ordinate, abscissa, terms)

    // Only an image outside the function's range rules out an argument.
    override fun periodicPreimage(function: CircularFunction, arg: ExactBox, image: ExactBox): ExactBox =
        if (function != CircularFunction.TAN && image.intersect(ExactBox.UNIT).isEmpty) ExactBox.EMPTY else arg

    // The image under an increasing function. `infimum` and `supremum` are its limits on the open sides of the box,
    // null where it is unbounded.
    private inline fun increasing(
        box: ExactBox,
        infimum: BigFraction? = null,
        supremum: BigFraction? = null,
        value: (BigFraction) -> RationalEnclosure,
    ): ExactBox {
        if (box.isEmpty) return ExactBox.EMPTY
        if (box.isPoint) return ExactBox.fromEnclosure(value(checkNotNull(box.lower)))
        return ExactBox(box.lower?.let { value(it).lower } ?: infimum, box.upper?.let { value(it).upper } ?: supremum)
    }

    override fun cut(operands: IntArray, coefficients: IntArray, result: Int, rhs: Int): ExactLinearCut =
        ExactLinearCut(
            operands, coefficients.map { BigFraction.ofLong(it.toLong()) },
            BigFraction.ofLong(result.toLong()), BigFraction.ofLong(rhs.toLong()),
        )

    override fun onOperand(cut: ExactLinearCut, operand: Int): ExactLinearCut =
        ExactLinearCut(IntArray(cut.argIndices.size) { operand }, cut.argCoeffs, cut.resultCoeff, cut.rhs, cut.strict)

    override fun squareCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> {
        val cuts = ArrayList<ExactLinearCut>(5)
        fun addTangent(at: BigFraction) {
            val slope = arithmetic.add(at, at)
            val rhs = arithmetic.multiply(at, at)
            if (slope.fitsExactLp() && rhs.fitsExactLp()) {
                cuts += ExactLinearCut(intArrayOf(0), listOf(slope), BigFraction.MINUS_ONE, rhs)
            }
        }
        addTangent(BigFraction.ZERO)
        box.lower?.takeIf { !it.isZero }?.let(::addTangent)
        box.upper?.takeIf { !it.isZero && it != box.lower }?.let(::addTangent)
        anchor?.let(::addTangent)
        val domain = box.toEnclosure()
        if (domain != null && !domain.isPoint) {
            val slope = arithmetic.add(domain.lower, domain.upper)
            val rhs = arithmetic.multiply(domain.lower, domain.upper).negated()
            if (slope.fitsExactLp() && rhs.fitsExactLp()) {
                cuts += ExactLinearCut(intArrayOf(0), listOf(slope.negated()), BigFraction.ONE, rhs)
            }
        }
        return cuts
    }

    override fun productCuts(left: ExactBox, right: ExactBox): List<ExactLinearCut> =
        arithmetic.exactProductEstimators(left, right)

    override fun quotientCuts(numerator: ExactBox, denominator: ExactBox, image: ExactBox): List<ExactLinearCut> =
        arithmetic.exactQuotientEstimators(numerator, denominator, image)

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
        val relaxation = arithmetic.relax(domain, arithmetic.anchorOrMidpoint(domain, anchor))
        return listOfNotNull(
            first,
            arithmetic.exactBoundedLine(domain, relaxation.lowerSlope, relaxation.lowerIntercept, upper = false),
            arithmetic.exactBoundedLine(domain, relaxation.upperSlope, relaxation.upperIntercept, upper = true),
        )
    }

    private fun unboundedExpTangent(anchor: BigFraction): ExactLinearCut? {
        val rounded = arithmetic.roundOutward(anchor, upper = false)
        val rawSlope = arithmetic.exp(RationalEnclosure.point(rounded), terms).lower
        val slope = arithmetic.roundOutward(rawSlope, upper = true)
        if (slope.signum() <= 0 || !slope.fitsExactLp()) return null
        val atSlope = arithmetic.log(RationalEnclosure.point(slope), terms)
        val rawIntercept = arithmetic.multiply(slope, arithmetic.add(BigFraction.ONE, atSlope.upper.negated()))
        val intercept = arithmetic.roundOutward(rawIntercept, upper = false)
        if (!intercept.fitsExactLp()) return null
        return ExactLinearCut(intArrayOf(0), listOf(slope), BigFraction.MINUS_ONE, intercept.negated())
    }

    private fun unboundedLogTangent(anchor: BigFraction): ExactLinearCut? {
        val rounded = arithmetic.roundOutward(anchor, upper = true)
        val slope = arithmetic.divide(BigFraction.ONE, rounded)
        val value = arithmetic.log(RationalEnclosure.point(rounded), terms).upper
        val intercept = arithmetic.roundOutward(arithmetic.add(value, BigFraction.MINUS_ONE), upper = true)
        if (!slope.fitsExactLp() || !intercept.fitsExactLp()) return null
        return ExactLinearCut(intArrayOf(0), listOf(slope.negated()), BigFraction.ONE, intercept)
    }

    override fun secantAbove(box: ExactBox, eval: (ExactBox) -> ExactBox): ExactLinearCut? {
        val domain = box.toEnclosure()?.takeUnless { it.isPoint } ?: return null
        return arithmetic.exactSecant(domain, convex = true, atPoint(eval))
    }

    // The norm of a rational direction is rarely rational, so no plane through the origin has unit length.
    override fun normSupport(args: List<ExactBox>, anchor: List<BigFraction>?): ExactLinearCut? = null

    override fun convexCuts(
        box: ExactBox,
        anchor: BigFraction?,
        eval: (ExactBox) -> ExactBox,
        deriv: (ExactBox) -> ExactBox,
    ): List<ExactLinearCut> =
        arithmetic.exactCurvedEstimators(box, anchor, convex = true, atPoint(eval), atPoint(deriv))

    override fun concaveCuts(
        box: ExactBox,
        anchor: BigFraction?,
        eval: (ExactBox) -> ExactBox,
        deriv: (ExactBox) -> ExactBox,
    ): List<ExactLinearCut> =
        arithmetic.exactCurvedEstimators(box, anchor, convex = false, atPoint(eval), atPoint(deriv))

    override fun sCurveCuts(
        box: ExactBox,
        anchor: BigFraction?,
        convexBelowZero: Boolean,
        eval: (ExactBox) -> ExactBox,
        deriv: (ExactBox) -> ExactBox,
    ): List<ExactLinearCut> =
        arithmetic.exactSCurveEstimators(box, anchor, convexBelowZero, atPoint(eval), atPoint(deriv))

    override fun stripCuts(
        box: ExactBox,
        anchor: BigFraction?,
        slopes: ExactBox,
        eval: (ExactBox) -> ExactBox,
    ): List<ExactLinearCut> {
        val range = slopes.toEnclosure() ?: return emptyList()
        return arithmetic.exactMvtStripEstimators(box, anchor, range, atPoint(eval))
    }

    override fun stripCuts(
        x0: ExactBox,
        x1: ExactBox,
        a0: BigFraction,
        a1: BigFraction,
        at: ExactBox,
        slopes0: ExactBox,
        slopes1: ExactBox,
    ): List<ExactLinearCut> = arithmetic.exactBivariateMvtEstimators(
        x0.toEnclosure() ?: return emptyList(),
        x1.toEnclosure() ?: return emptyList(),
        a0,
        a1,
        at.toEnclosure() ?: return emptyList(),
        slopes0.toEnclosure() ?: return emptyList(),
        slopes1.toEnclosure() ?: return emptyList(),
    )

    private inline fun atPoint(
        crossinline function: (ExactBox) -> ExactBox,
    ): (BigFraction) -> RationalEnclosure? = { function(ExactBox.point(it)).toEnclosure() }
}
