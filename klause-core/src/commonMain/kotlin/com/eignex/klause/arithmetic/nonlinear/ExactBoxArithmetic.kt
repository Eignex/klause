package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.numbers.BigFraction

private val HALF = BigFraction.of(1L, 2L)
private val TWO = BigFraction.ofLong(2L)
private val LOGISTIC_RANGE = ExactBox(BigFraction.ZERO, BigFraction.ONE)
private val COSH_RANGE = ExactBox(BigFraction.ONE, null)

// Exact rational operator dispatch over ExactRationalArithmetic.
// Algebraic and piecewise-linear operators run directly on ExactBoxArithmetic; transcendental
// operators delegate to TranscendentalBoxArithmetic when the caller supplies TranscendentalArithmetic.
@InternalKlauseApi
object ExactNonlinearTable {
    fun forward(
        op: NonlinearOperator,
        args: List<ExactBox>,
        arithmetic: ExactRationalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): ExactBox = with(NonlinearFunctionTable) { arithmetic.boxArithmetic(terms).forward(op, args) }

    // Null signals an empty operand.
    fun backward(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
        arithmetic: ExactRationalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): List<ExactBox>? = with(NonlinearFunctionTable) { arithmetic.boxArithmetic(terms).backward(op, args, image) }

    fun estimators(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
        anchor: List<BigFraction>? = null,
        arithmetic: ExactRationalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): List<ExactLinearCut> =
        with(NonlinearFunctionTable) { arithmetic.boxArithmetic(terms).estimators(op, args, image, anchor) }
}

// Certified rational boxes for algebraic operators; subclasses add transcendental enclosures.
@InternalKlauseApi
open class ExactBoxArithmetic(
    protected val arithmetic: ExactRationalArithmetic,
    protected val terms: Int,
) : BoxArithmetic<BigFraction, ExactBox, ExactLinearCut>() {
    override val empty: ExactBox get() = ExactBox.EMPTY
    override val entire: ExactBox get() = ExactBox.ENTIRE
    override val zero: ExactBox get() = ExactBox.ZERO
    override val one: ExactBox get() = ExactBox.ONE
    override val unit: ExactBox get() = ExactBox.UNIT
    override val nonnegative: ExactBox get() = ExactBox.NONNEGATIVE
    override val pi: ExactBox get() = ExactBox.ENTIRE
    override val halfPi: ExactBox get() = ExactBox.ENTIRE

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

    override fun exp(box: ExactBox): ExactBox = if (box.isEmpty) ExactBox.EMPTY else ExactBox.NONNEGATIVE

    override fun log(box: ExactBox): ExactBox = when {
        box.isEmpty -> ExactBox.EMPTY
        box.upper != null && box.upper.signum() <= 0 -> ExactBox.EMPTY
        else -> ExactBox.ENTIRE
    }

    override fun logistic(box: ExactBox): ExactBox = if (box.isEmpty) ExactBox.EMPTY else LOGISTIC_RANGE

    override fun logisticInverse(image: ExactBox): ExactBox = when {
        image.isEmpty -> ExactBox.EMPTY
        image.upper != null && image.upper.signum() <= 0 -> ExactBox.EMPTY
        image.lower != null && image.lower >= BigFraction.ONE -> ExactBox.EMPTY
        else -> ExactBox.ENTIRE
    }

    override fun sinh(box: ExactBox): ExactBox = if (box.isEmpty) ExactBox.EMPTY else ExactBox.ENTIRE
    override fun cosh(box: ExactBox): ExactBox = if (box.isEmpty) ExactBox.EMPTY else COSH_RANGE
    override fun tanh(box: ExactBox): ExactBox = if (box.isEmpty) ExactBox.EMPTY else ExactBox.UNIT
    override fun asinh(box: ExactBox): ExactBox = if (box.isEmpty) ExactBox.EMPTY else ExactBox.ENTIRE

    override fun acosh(box: ExactBox): ExactBox =
        if (box.intersect(COSH_RANGE).isEmpty) ExactBox.EMPTY else ExactBox.NONNEGATIVE

    override fun atanh(box: ExactBox): ExactBox = when {
        box.isEmpty -> ExactBox.EMPTY
        box.upper != null && box.upper <= BigFraction.MINUS_ONE -> ExactBox.EMPTY
        box.lower != null && box.lower >= BigFraction.ONE -> ExactBox.EMPTY
        else -> ExactBox.ENTIRE
    }

    override fun circular(function: CircularFunction, box: ExactBox): ExactBox = when {
        box.isEmpty -> ExactBox.EMPTY
        function == CircularFunction.SIN || function == CircularFunction.COS -> ExactBox.UNIT
        else -> ExactBox.ENTIRE
    }

    override fun atan2(op: NonlinearOperator.Atan2, ordinate: ExactBox, abscissa: ExactBox): ExactBox =
        if (ordinate.isEmpty || abscissa.isEmpty) ExactBox.EMPTY else ExactBox.ENTIRE

    // Only an image outside the function's range rules out an argument.
    override fun periodicPreimage(function: CircularFunction, arg: ExactBox, image: ExactBox): ExactBox =
        if (function != CircularFunction.TAN && image.intersect(ExactBox.UNIT).isEmpty) ExactBox.EMPTY else arg

    // The image under an increasing function. `infimum` and `supremum` are its limits on the open sides of the box,
    // null where it is unbounded.
    protected inline fun increasing(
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

    override fun expCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> =
        listOf(cut(intArrayOf(0), intArrayOf(1), -1, -1))

    override fun logCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> =
        listOf(cut(intArrayOf(0), intArrayOf(-1), 1, -1))

    override fun waveCuts(function: CircularFunction, box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> =
        emptyList()

    override fun atanCuts(box: ExactBox, anchor: BigFraction?): List<ExactLinearCut> = emptyList()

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
