package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.atan2Image
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.util.numbers.BigFraction
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

private val HALF_PI_RANGE = RealBox(-halfPiBox.upper, halfPiBox.upper)
private val PI_RANGE = RealBox(0.0, piBox.upper)

// Outward-rounded binary64 boxes.
internal class NumericalBoxArithmetic(private val onStep: () -> Unit) :
    BoxArithmetic<Double, RealBox, NumericalLinearCut>() {
    override val empty: RealBox get() = RealBox.EMPTY
    override val entire: RealBox get() = RealBox.ENTIRE
    override val zero: RealBox get() = RealBox.ZERO
    override val one: RealBox get() = RealBox.ONE
    override val unit: RealBox get() = RealBox.UNIT
    override val nonnegative: RealBox get() = RealBox.NONNEGATIVE
    override val pi: RealBox get() = piBox
    override val halfPi: RealBox get() = halfPiBox

    override fun step() = onStep()
    override fun point(value: Double): RealBox = RealBox.point(value)
    override fun constant(value: BigFraction): RealBox = value.outwardRealBox()
    override fun pointValue(box: RealBox): BigFraction? = if (box.isPoint) BigFraction.ofDouble(box.lower) else null

    override fun anchorOrMidpoint(box: RealBox, anchor: Double?): Double =
        anchor?.takeIf { it.isFinite() && it in box } ?: box.midpoint()

    override fun add(a: RealBox, b: RealBox): RealBox = a.plusOutward(b)
    override fun multiply(a: RealBox, b: RealBox): RealBox = a.timesOutward(b)
    override fun square(box: RealBox): RealBox = box.squareOutward()
    override fun reciprocal(box: RealBox): RealBox = numericalReciprocalBox(box)
    override fun quotient(numerator: RealBox, denominator: RealBox): RealBox =
        numericalQuotientBox(numerator, denominator)

    // One division per operand: a divisor of both signs leaves the target alone on the binary64 path.
    override fun productOperand(target: RealBox, other: RealBox, image: RealBox): RealBox =
        if (other.containsZero && image.containsZero) target else target.intersect(quotient(image, other))

    override fun sqrt(box: RealBox): RealBox = box.sqrtOutward()

    override fun increasingPower(box: RealBox, exponent: Int): RealBox {
        val image = increasingImage(box) {
            if (it.isFinite()) numericalIntPowerPoint(it, exponent, onStep) else RealBox(it, it)
        }
        return if (box.lower >= 0.0) RealBox(image.lower.coerceAtLeast(0.0), image.upper) else image
    }

    override fun root(box: RealBox, degree: Int): RealBox = if (box.isEmpty) RealBox.EMPTY else RealBox(
        numericalPositiveNthRoot(box.lower, degree, upper = false, onStep),
        numericalPositiveNthRoot(box.upper, degree, upper = true, onStep),
    )

    override fun integers(box: RealBox, odd: Boolean): RealBox {
        if (box.isEmpty) return RealBox.EMPTY
        // Beyond this size neither parity nor the next integer is representable, and an open box has no such bound.
        if (maxOf(-box.lower, box.upper) > MAX_EXACT_INTEGER_DOUBLE) return box
        val shift = if (odd) 1.0 else 0.0
        val lower = 2.0 * ceil((box.lower - shift) * 0.5) + shift
        val upper = 2.0 * floor((box.upper - shift) * 0.5) + shift
        return if (lower <= upper) RealBox(lower, upper) else RealBox.EMPTY
    }

    override fun exp(box: RealBox): RealBox = numericalExpBox(box, onStep)
    override fun log(box: RealBox): RealBox = numericalLogBox(box, onStep)
    override fun logistic(box: RealBox): RealBox = increasingImage(box) { numericalLogisticPoint(it, onStep) }
    override fun logisticInverse(image: RealBox): RealBox = numericalLogisticInverse(image, onStep)
    override fun sinh(box: RealBox): RealBox = increasingImage(box) { numericalSinhPoint(it, onStep) }
    override fun cosh(box: RealBox): RealBox =
        increasingImage(box.magnitude()) { numericalCoshPoint(it, onStep) }
    override fun tanh(box: RealBox): RealBox = increasingImage(box) { numericalTanhPoint(it, onStep) }
    override fun asinh(box: RealBox): RealBox = numericalAsinhBox(box, onStep)
    override fun acosh(box: RealBox): RealBox = numericalAcoshBox(box, onStep)
    override fun atanh(box: RealBox): RealBox = numericalAtanhBox(box, onStep)

    override fun circular(function: CircularFunction, box: RealBox): RealBox {
        if (box.isEmpty) return RealBox.EMPTY
        circularImage(function, box.lower, box.upper, onStep)?.let { return RealBox.fromFloatInterval(it) }
        return when (function) {
            CircularFunction.SIN, CircularFunction.COS -> RealBox.UNIT
            CircularFunction.TAN -> RealBox.ENTIRE
            CircularFunction.ASIN, CircularFunction.ATAN -> HALF_PI_RANGE
            CircularFunction.ACOS -> PI_RANGE
        }
    }

    override fun atan2(op: NonlinearOperator.Atan2, ordinate: RealBox, abscissa: RealBox): RealBox =
        RealBox.fromFloatInterval(
            atan2Image(
                ordinate.lower, ordinate.upper, abscissa.lower, abscissa.upper,
                op.negativeZeroOrdinate, op.negativeZeroAbscissa,
                op.ordinateIncludesZero, op.abscissaIncludesZero, onStep,
            ),
        )

    override fun periodicPreimage(function: CircularFunction, arg: RealBox, image: RealBox): RealBox =
        when (function) {
            CircularFunction.SIN -> numericalWaveBackward(arg, image, phase = 0, onStep)
            CircularFunction.COS -> numericalWaveBackward(arg, image, phase = 1, onStep)
            CircularFunction.TAN -> numericalTanBackward(arg, image, onStep)
            else -> arg
        }

    override fun cut(operands: IntArray, coefficients: IntArray, result: Int, rhs: Int): NumericalLinearCut =
        NumericalLinearCut(
            operands, DoubleArray(coefficients.size) { coefficients[it].toDouble() }, result.toDouble(), rhs.toDouble(),
        )

    override fun onOperand(cut: NumericalLinearCut, operand: Int): NumericalLinearCut =
        NumericalLinearCut(
            IntArray(cut.argIndices.size) { operand }, cut.argCoeffs, cut.resultCoeff, cut.rhs, cut.strict,
        )

    override fun squareCuts(box: RealBox, anchor: Double?): List<NumericalLinearCut> {
        val cuts = ArrayList<NumericalLinearCut>(5)
        fun addTangent(at: Double) {
            if (!at.isFinite()) return
            addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0), doubleArrayOf(2.0 * at), -1.0, productUpper(at, at)))
        }
        addTangent(0.0)
        if (box.lower != 0.0) addTangent(box.lower)
        if (box.upper != 0.0 && box.upper != box.lower) addTangent(box.upper)
        anchor?.let(::addTangent)
        val slope = box.lower + box.upper
        if (box.isBounded && !box.isPoint && slope.isFinite()) {
            fun outward(x: Double): Double {
                val diff = x - slope
                return productUpper(x, if (x >= 0.0) diff.nextUp() else diff.nextDown())
            }
            val rhs = maxOf(outward(box.lower), outward(box.upper))
            addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0), doubleArrayOf(-slope), 1.0, rhs))
        }
        return cuts
    }

    override fun productCuts(left: RealBox, right: RealBox): List<NumericalLinearCut> =
        productNumericalEstimators(left, right)

    override fun quotientCuts(numerator: RealBox, denominator: RealBox, image: RealBox): List<NumericalLinearCut> =
        quotientNumericalEstimators(numerator, denominator, image)

    override fun expCuts(box: RealBox, anchor: Double?): List<NumericalLinearCut> {
        val cuts = ArrayList<NumericalLinearCut>(5)
        fun addTangent(at: Double) {
            if (!at.isFinite()) return
            val slope = numericalExponential(at, onStep).lower
            if (slope <= 0.0 || !slope.isFinite()) return
            val rhs = if (at == 0.0) -slope else productUpper(slope, (at - 1.0).nextUp())
            addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0), doubleArrayOf(slope), -1.0, rhs))
        }
        addTangent(0.0)
        if (box.lower != 0.0) addTangent(box.lower)
        if (box.upper != 0.0 && box.upper != box.lower) addTangent(box.upper)
        anchor?.let(::addTangent)
        secantAbove(box, ::exp)?.let(cuts::add)
        return cuts
    }

    override fun logCuts(box: RealBox, anchor: Double?): List<NumericalLinearCut> {
        val valid = box.intersect(RealBox.NONNEGATIVE)
        if (valid.isEmpty || valid.isNonpositive) return emptyList()
        val cuts = ArrayList<NumericalLinearCut>(5)
        cuts += cut(intArrayOf(0), intArrayOf(-1), 1, -1)
        fun addTangent(at: Double) {
            if (!at.isFinite() || at <= 0.0) return
            // The slope errs upward, which is the safe side because the argument is positive.
            val slope = divideUpper(1.0, at)
            addFiniteCut(cuts, unaryUpperCut(slope, (log(RealBox.point(at)).upper - 1.0).nextUp()))
        }
        addTangent(valid.lower)
        addTangent(valid.upper)
        anchor?.let(::addTangent)
        if (valid.isBounded && valid.isPositive && !valid.isPoint) {
            val atLower = log(RealBox.point(valid.lower)).lower
            val atUpper = log(RealBox.point(valid.upper)).lower
            addFiniteCut(cuts, concaveSecantLower(valid.lower, valid.upper, atLower, atUpper))
        }
        return cuts
    }

    override fun waveCuts(function: CircularFunction, box: RealBox, anchor: Double?): List<NumericalLinearCut> {
        if (!box.isBounded || box.isPoint) return emptyList()
        val slopes = if (function == CircularFunction.SIN) circular(CircularFunction.COS, box)
        else circular(CircularFunction.SIN, box).negate()
        return stripCuts(box, anchor, slopes) { circular(function, it) }
    }

    override fun atanCuts(box: RealBox, anchor: Double?): List<NumericalLinearCut> =
        sCurveCuts(box, anchor, convexBelowZero = true, { circular(CircularFunction.ATAN, it) }) {
            reciprocal(add(one, square(it)))
        }

    override fun secantAbove(box: RealBox, eval: (RealBox) -> RealBox): NumericalLinearCut? {
        if (!box.isBounded || box.isPoint) return null
        val atLower = eval(RealBox.point(box.lower)).upper
        val atUpper = eval(RealBox.point(box.upper)).upper
        return convexSecantUpper(box.lower, box.upper, atLower, atUpper)?.takeIf { it.isFinite() }
    }

    override fun normSupport(args: List<RealBox>, anchor: List<Double>?): NumericalLinearCut? =
        euclideanNormSupport(args, anchor)

    override fun convexCuts(
        box: RealBox,
        anchor: Double?,
        eval: (RealBox) -> RealBox,
        deriv: (RealBox) -> RealBox,
    ): List<NumericalLinearCut> = convexNumericalEstimators(box, anchor, atPoint(eval), atPoint(deriv))

    override fun concaveCuts(
        box: RealBox,
        anchor: Double?,
        eval: (RealBox) -> RealBox,
        deriv: (RealBox) -> RealBox,
    ): List<NumericalLinearCut> = concaveNumericalEstimators(box, anchor, atPoint(eval), atPoint(deriv))

    override fun sCurveCuts(
        box: RealBox,
        anchor: Double?,
        convexBelowZero: Boolean,
        eval: (RealBox) -> RealBox,
        deriv: (RealBox) -> RealBox,
    ): List<NumericalLinearCut> =
        sCurveNumericalEstimators(box, anchor, convexBelowZero, inflection = 0.0, atPoint(eval), atPoint(deriv))

    override fun stripCuts(
        box: RealBox,
        anchor: Double?,
        slopes: RealBox,
        eval: (RealBox) -> RealBox,
    ): List<NumericalLinearCut> = mvtStripNumericalEstimators(box, anchor, slopes, atPoint(eval))

    override fun stripCuts(
        x0: RealBox,
        x1: RealBox,
        a0: Double,
        a1: Double,
        at: RealBox,
        slopes0: RealBox,
        slopes1: RealBox,
    ): List<NumericalLinearCut> = bivariateMvtEstimators(x0, x1, a0, a1, at, slopes0, slopes1)

    private inline fun atPoint(crossinline function: (RealBox) -> RealBox): (Double) -> RealBox =
        { function(RealBox.point(it)) }
}
