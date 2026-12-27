package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.atan2Image
import com.eignex.klause.arithmetic.transcendental.atanRelaxation
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.arithmetic.transcendental.expRelaxation
import com.eignex.klause.arithmetic.transcendental.logRelaxation
import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.arithmetic.transcendental.trigRelaxation
import com.eignex.klause.util.CircularFunction
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.cosh
import kotlin.math.hypot
import kotlin.math.ln
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.pow
import kotlin.math.sin
import kotlin.math.sinh
import kotlin.math.sqrt

/**
 * Single operator table for spatial branch-and-bound.
 *
 * Every [NonlinearOperator] provides three uniform entries read by both numerical (outward binary64)
 * and exact (certified [RationalEnclosure]) modes:
 * 1. Forward interval evaluation ([forwardNumerical], [forwardExact]).
 * 2. Backward bound propagation ([backwardNumerical], [backwardExact]).
 * 3. Valid linear under-/over-estimators over the current box ([estimatorsNumerical], [estimatorsExact]).
 */
internal object NonlinearFunctionTable {

    // -------------------------------------------------------------------------
    // 1. Forward interval evaluation (numerical)
    // -------------------------------------------------------------------------

    @Suppress("CyclomaticComplexMethod")
    fun forwardNumerical(op: NonlinearOperator, args: List<RealBox>, step: () -> Unit = {}): RealBox {
        require(args.size == op.arity)
        if (args.any { it.isEmpty }) return RealBox.EMPTY
        step()
        return when (op) {
            NonlinearOperator.Square -> args[0].squareOutward()
            NonlinearOperator.Product -> args[0].timesOutward(args[1])
            NonlinearOperator.Reciprocal -> numericalReciprocalBox(args[0])
            NonlinearOperator.Quotient -> numericalQuotientBox(args[0], args[1])
            is NonlinearOperator.IntPower -> numericalIntPowerBox(args[0], op.exponent, step)
            NonlinearOperator.Sqrt -> args[0].sqrtOutward()
            is NonlinearOperator.RationalPower -> numericalRationalPowerBox(args[0], op.exponent, step)
            is NonlinearOperator.SignedPower -> numericalSignedPowerBox(args[0], op.exponent, step)
            NonlinearOperator.VariablePower -> numericalVariablePowerBox(args[0], args[1], step)
            NonlinearOperator.Exp -> numericalExpBox(args[0], step)
            is NonlinearOperator.ExpBase -> numericalExpBaseBox(args[0], op.base, step)
            NonlinearOperator.Log -> numericalLogBox(args[0], step)
            is NonlinearOperator.LogBase -> numericalLogBaseBox(args[0], op.base, step)
            NonlinearOperator.Logistic -> numericalLogisticBox(args[0], step)
            NonlinearOperator.Sin -> circularBox(CircularFunction.SIN, args[0], step) ?: RealBox.UNIT
            NonlinearOperator.Cos -> circularBox(CircularFunction.COS, args[0], step) ?: RealBox.UNIT
            NonlinearOperator.Tan -> circularBox(CircularFunction.TAN, args[0], step) ?: RealBox.ENTIRE
            NonlinearOperator.Asin -> unitDomainBox(CircularFunction.ASIN, args[0], step)
            NonlinearOperator.Acos -> unitDomainBox(CircularFunction.ACOS, args[0], step)
            NonlinearOperator.Atan -> circularBox(CircularFunction.ATAN, args[0], step)
                ?: RealBox(-halfPiBox.upper, halfPiBox.upper)
            is NonlinearOperator.Atan2 -> {
                val img = atan2Image(
                    args[0].lower, args[0].upper, args[1].lower, args[1].upper,
                    op.negativeZeroOrdinate, op.negativeZeroAbscissa,
                    op.ordinateIncludesZero, op.abscissaIncludesZero, step,
                )
                RealBox.fromFloatInterval(img)
            }
            NonlinearOperator.Sinh -> numericalSinhBox(args[0], step)
            NonlinearOperator.Cosh -> numericalCoshBox(args[0], step)
            NonlinearOperator.Tanh -> numericalTanhBox(args[0], step)
            NonlinearOperator.Asinh -> numericalAsinhBox(args[0], step)
            NonlinearOperator.Acosh -> numericalAcoshBox(args[0], step)
            NonlinearOperator.Atanh -> numericalAtanhBox(args[0], step)
            is NonlinearOperator.EuclideanNorm -> {
                var sumSq = RealBox.ZERO
                for (arg in args) sumSq = sumSq.plusOutward(arg.squareOutward())
                sumSq.sqrtOutward()
            }
            NonlinearOperator.Abs -> RealBox(args[0].nearestMagnitude(), args[0].farthestMagnitude())
            is NonlinearOperator.Minimum -> {
                var lo = Double.POSITIVE_INFINITY
                var hi = Double.POSITIVE_INFINITY
                for (arg in args) {
                    if (arg.lower < lo) lo = arg.lower
                    if (arg.upper < hi) hi = arg.upper
                }
                RealBox(lo, hi)
            }
            is NonlinearOperator.Maximum -> {
                var lo = Double.NEGATIVE_INFINITY
                var hi = Double.NEGATIVE_INFINITY
                for (arg in args) {
                    if (arg.lower > lo) lo = arg.lower
                    if (arg.upper > hi) hi = arg.upper
                }
                RealBox(lo, hi)
            }
        }
    }

    // -------------------------------------------------------------------------
    // 2. Backward bound propagation (numerical); null signals empty/conflict.
    // -------------------------------------------------------------------------

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun backwardNumerical(
        op: NonlinearOperator,
        args: List<RealBox>,
        image: RealBox,
        step: () -> Unit = {},
    ): List<RealBox>? {
        require(args.size == op.arity)
        if (image.isEmpty || args.any { it.isEmpty }) return null
        step()
        val updated: List<RealBox> = when (op) {
            NonlinearOperator.Square -> {
                val y = image.intersect(RealBox.NONNEGATIVE)
                if (y.isEmpty) return null
                val rHi = if (y.upper.isFinite()) sqrt(y.upper).nextUp() else Double.POSITIVE_INFINITY
                val rLo = if (y.lower > 0.0) sqrt(y.lower).nextDown().coerceAtLeast(0.0) else 0.0
                val x = intersectSymmetricMagnitude(args[0], rLo, rHi)
                listOf(x)
            }
            NonlinearOperator.Product -> {
                val a = args[0]
                val b = args[1]
                val newA = backwardProductOperand(a, b, image)
                val newB = backwardProductOperand(b, newA, image)
                listOf(newA, newB)
            }
            NonlinearOperator.Reciprocal -> {
                if (image.isPoint && image.lower == 0.0) return null
                val inv = numericalReciprocalBox(image)
                listOf(args[0].intersect(inv))
            }
            NonlinearOperator.Quotient -> {
                // y = u / v  <=>  u = y * v, v != 0
                val u = args[0]
                val v = args[1]
                if (v.isPoint && v.lower == 0.0) return null
                val newU = u.intersect(image.timesOutward(v))
                val newV = if (image.lower > 0.0 || image.upper < 0.0) {
                    v.intersect(numericalQuotientBox(newU, image))
                } else v
                if (newV.isPoint && newV.lower == 0.0) return null
                listOf(newU, newV)
            }
            is NonlinearOperator.IntPower -> listOf(backwardIntPowerNumerical(args[0], op.exponent, image, step))
            NonlinearOperator.Sqrt -> {
                val y = image.intersect(RealBox.NONNEGATIVE)
                if (y.isEmpty) return null
                listOf(args[0].intersect(RealBox.NONNEGATIVE).intersect(y.squareOutward()))
            }
            is NonlinearOperator.RationalPower ->
                listOf(backwardRationalPowerNumerical(args[0], op.exponent, image, step))
            is NonlinearOperator.SignedPower -> {
                val invExp = op.exponent.reciprocal()
                listOf(args[0].intersect(numericalSignedPowerBox(image, invExp, step)))
            }
            NonlinearOperator.VariablePower -> backwardVariablePowerNumerical(args[0], args[1], image, step)
            NonlinearOperator.Exp -> {
                if (image.upper <= 0.0) return null
                val logImg = numericalLogBox(image, step)
                listOf(args[0].intersect(logImg))
            }
            is NonlinearOperator.ExpBase -> {
                if (image.upper <= 0.0) return null
                if (op.base == BigFraction.ONE) {
                    if (1.0 !in image) return null
                    listOf(args[0])
                } else {
                    val logBase = numericalLogBaseBox(image, op.base, step)
                    listOf(args[0].intersect(logBase))
                }
            }
            NonlinearOperator.Log -> {
                listOf(backwardLogNumerical(args[0]) { numericalExpBox(image, step) } ?: return null)
            }
            is NonlinearOperator.LogBase -> {
                listOf(backwardLogNumerical(args[0]) { numericalExpBaseBox(image, op.base, step) } ?: return null)
            }
            NonlinearOperator.Logistic -> {
                val inv = numericalLogisticInverse(image, step)
                if (inv.isEmpty) return null
                listOf(args[0].intersect(inv))
            }
            NonlinearOperator.Sin -> listOf(numericalWaveBackward(args[0], image, phase = 0, step))
            NonlinearOperator.Cos -> listOf(numericalWaveBackward(args[0], image, phase = 1, step))
            NonlinearOperator.Tan -> listOf(numericalTanBackward(args[0], image, step))
            NonlinearOperator.Asin -> {
                val y = image.intersect(RealBox(-halfPiBox.upper, halfPiBox.upper))
                if (y.isEmpty) return null
                val sinY = circularBox(CircularFunction.SIN, y, step) ?: RealBox.UNIT
                listOf(args[0].intersect(RealBox.UNIT).intersect(sinY))
            }
            NonlinearOperator.Acos -> {
                val y = image.intersect(RealBox(0.0, piBox.upper))
                if (y.isEmpty) return null
                val cosY = circularBox(CircularFunction.COS, y, step) ?: RealBox.UNIT
                listOf(args[0].intersect(RealBox.UNIT).intersect(cosY))
            }
            NonlinearOperator.Atan -> {
                if (image.upper <= -halfPiBox.upper || image.lower >= halfPiBox.upper) return null
                val tightened = if (image.lower > -halfPiBox.lower && image.upper < halfPiBox.lower) {
                    args[0].intersect(circularBox(CircularFunction.TAN, image, step) ?: RealBox.ENTIRE)
                } else args[0]
                listOf(tightened)
            }
            is NonlinearOperator.Atan2 -> backwardAtan2Numerical(args[0], args[1], image, step)
            NonlinearOperator.Sinh -> listOf(args[0].intersect(numericalAsinhBox(image, step)))
            NonlinearOperator.Cosh -> {
                val y = image.intersect(RealBox(1.0, Double.POSITIVE_INFINITY))
                if (y.isEmpty) return null
                val inv = numericalAcoshBox(y, step)
                listOf(intersectSymmetricMagnitude(args[0], inv.lower, inv.upper))
            }
            NonlinearOperator.Tanh -> {
                val inv = numericalAtanhBox(image, step)
                if (inv.isEmpty) return null
                listOf(args[0].intersect(inv))
            }
            NonlinearOperator.Asinh -> listOf(args[0].intersect(numericalSinhBox(image, step)))
            NonlinearOperator.Acosh -> {
                val y = image.intersect(RealBox.NONNEGATIVE)
                if (y.isEmpty) return null
                listOf(args[0].intersect(RealBox(1.0, Double.POSITIVE_INFINITY)).intersect(numericalCoshBox(y, step)))
            }
            NonlinearOperator.Atanh -> {
                val inv = numericalTanhBox(image, step)
                val tightened = args[0].intersect(inv)
                if (tightened.isEmpty || tightened.upper <= -1.0 || tightened.lower >= 1.0) return null
                listOf(tightened)
            }
            is NonlinearOperator.EuclideanNorm -> backwardEuclideanNormNumerical(args, image, step) ?: return null
            NonlinearOperator.Abs -> {
                val y = image.intersect(RealBox.NONNEGATIVE)
                if (y.isEmpty) return null
                listOf(intersectSymmetricMagnitude(args[0], y.lower, y.upper))
            }
            is NonlinearOperator.Minimum -> {
                val out = MutableList(args.size) { i ->
                    args[i].intersect(RealBox(image.lower, Double.POSITIVE_INFINITY))
                }
                tightenOnlyAttaining(out, { it.lower <= image.upper }) {
                    it.intersect(RealBox(Double.NEGATIVE_INFINITY, image.upper))
                } ?: return null
            }
            is NonlinearOperator.Maximum -> {
                val out = MutableList(args.size) { i ->
                    args[i].intersect(RealBox(Double.NEGATIVE_INFINITY, image.upper))
                }
                tightenOnlyAttaining(out, { it.upper >= image.lower }) {
                    it.intersect(RealBox(image.lower, Double.POSITIVE_INFINITY))
                } ?: return null
            }
        }
        return if (updated.any { it.isEmpty }) null else updated
    }

    // Prefix and suffix sums compute every excluded-coordinate sum in linear time without Inf - Inf cancellation.
    private fun backwardEuclideanNormNumerical(
        args: List<RealBox>,
        image: RealBox,
        step: () -> Unit,
    ): List<RealBox>? {
        val y = image.intersect(RealBox.NONNEGATIVE)
        if (y.isEmpty) return null
        val ySq = y.squareOutward()
        val n = args.size
        val sqBoxes = Array(n) { i ->
            step()
            args[i].squareOutward()
        }
        val prefixLo = DoubleArray(n)
        val prefixHi = DoubleArray(n)
        var totalSqLo = 0.0
        var totalSqHi = 0.0
        for (i in 0 until n) {
            step()
            prefixLo[i] = totalSqLo
            prefixHi[i] = totalSqHi
            totalSqLo = outwardAddLower(totalSqLo, sqBoxes[i].lower)
            totalSqHi = outwardAddUpper(totalSqHi, sqBoxes[i].upper)
        }
        return if (totalSqLo > ySq.upper || totalSqHi < ySq.lower) {
            null
        } else {
            val out = arrayOfNulls<RealBox>(n)
            var suffixLo = 0.0
            var suffixHi = 0.0
            for (i in n - 1 downTo 0) {
                step()
                val otherLo = outwardAddLower(prefixLo[i], suffixLo)
                val otherHi = outwardAddUpper(prefixHi[i], suffixHi)
                val maxSqI = outwardAddUpper(ySq.upper, -otherLo).coerceAtLeast(0.0)
                val minSqI = if (otherHi.isFinite()) outwardAddLower(ySq.lower, -otherHi).coerceAtLeast(0.0) else 0.0
                val rHi = if (maxSqI.isFinite()) sqrt(maxSqI).nextUp() else Double.POSITIVE_INFINITY
                val rLo = if (minSqI > 0.0) sqrt(minSqI).nextDown().coerceAtLeast(0.0) else 0.0
                out[i] = intersectSymmetricMagnitude(args[i], rLo, rHi)
                suffixLo = outwardAddLower(suffixLo, sqBoxes[i].lower)
                suffixHi = outwardAddUpper(suffixHi, sqBoxes[i].upper)
            }
            List(n) { requireNotNull(out[it]) }
        }
    }

    // -------------------------------------------------------------------------
    // 3. Linear estimators (numerical)
    // -------------------------------------------------------------------------

    @Suppress("CyclomaticComplexMethod", "LongMethod")
    fun estimatorsNumerical(
        op: NonlinearOperator,
        args: List<RealBox>,
        image: RealBox,
        anchor: DoubleArray? = null,
        step: () -> Unit = {},
    ): List<NumericalLinearCut> {
        require(args.size == op.arity)
        if (args.any { it.isEmpty } || image.isEmpty) return emptyList()
        step()
        val a0 = anchor?.getOrNull(0)
        return when (op) {
            NonlinearOperator.Square -> {
                val box = args[0]
                val cuts = ArrayList<NumericalLinearCut>(5)
                fun addSqTan(at: Double) {
                    if (!at.isFinite()) return
                    val slope = 2.0 * at
                    val rhs = productUpper(at, at)
                    addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0), doubleArrayOf(slope), -1.0, rhs))
                }
                addSqTan(0.0)
                if (box.lower.isFinite() && box.lower != 0.0) addSqTan(box.lower)
                if (box.upper.isFinite() && box.upper != 0.0 && box.upper != box.lower) addSqTan(box.upper)
                if (a0 != null && a0.isFinite()) addSqTan(a0)
                if (box.isBounded && !box.isPoint) {
                    val slope = box.lower + box.upper
                    if (slope.isFinite()) {
                        fun outward(x: Double): Double {
                            val diff = x - slope
                            val rounded = if (x >= 0.0) diff.nextUp() else diff.nextDown()
                            return productUpper(x, rounded)
                        }
                        val rhs = maxOf(outward(box.lower), outward(box.upper))
                        addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0), doubleArrayOf(-slope), 1.0, rhs))
                    }
                }
                cuts
            }
            NonlinearOperator.Product -> productNumericalEstimators(args[0], args[1])
            NonlinearOperator.Reciprocal -> {
                val box = args[0]
                val eval: (Double) -> RealBox = { x -> numericalReciprocalBox(RealBox.point(x)) }
                val deriv: (Double) -> RealBox = { x ->
                    numericalReciprocalBox(RealBox.point(x).squareOutward()).negate()
                }
                when {
                    box.lower > 0.0 -> convexNumericalEstimators(box, a0, eval, deriv)
                    box.upper < 0.0 -> concaveNumericalEstimators(box, a0, eval, deriv)
                    else -> emptyList()
                }
            }
            NonlinearOperator.Quotient -> quotientNumericalEstimators(args[0], args[1], image)
            is NonlinearOperator.IntPower -> intPowerNumericalEstimators(args[0], op.exponent, a0, step)
            NonlinearOperator.Sqrt -> {
                val box = args[0].intersect(RealBox.NONNEGATIVE)
                concaveNumericalEstimators(
                    box, a0,
                    eval = { x -> RealBox.point(x).sqrtOutward() },
                    deriv = { x ->
                        if (x <= 0.0) RealBox(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
                        else numericalReciprocalBox(RealBox.point(x).sqrtOutward().timesOutward(RealBox.point(2.0)))
                    },
                )
            }
            is NonlinearOperator.RationalPower -> rationalPowerNumericalEstimators(args[0], op.exponent, a0, step)
            is NonlinearOperator.SignedPower -> signedPowerNumericalEstimators(args[0], op.exponent, a0, step)
            NonlinearOperator.VariablePower -> variablePowerNumericalEstimators(args[0], args[1], anchor, step)
            NonlinearOperator.Exp -> expNumericalEstimators(args[0], a0, step)
            is NonlinearOperator.ExpBase -> expBaseNumericalEstimators(args[0], op.base, a0, step)
            NonlinearOperator.Log -> logNumericalEstimators(args[0], a0, step)
            is NonlinearOperator.LogBase -> logBaseNumericalEstimators(args[0], op.base, a0, step)
            NonlinearOperator.Logistic -> sCurveNumericalEstimators(
                args[0], a0, convexBelowInflection = true, inflection = 0.0,
                eval = { x -> numericalLogisticPoint(x, step) },
                deriv = { x ->
                    val s = numericalLogisticPoint(x, step)
                    s.timesOutward(RealBox.ONE.minusOutward(s))
                },
            )
            NonlinearOperator.Sin -> waveNumericalEstimators(CircularFunction.SIN, args[0], a0, step)
            NonlinearOperator.Cos -> waveNumericalEstimators(CircularFunction.COS, args[0], a0, step)
            NonlinearOperator.Tan -> tanNumericalEstimators(args[0], a0, step)
            NonlinearOperator.Asin -> {
                val box = args[0].intersect(RealBox.UNIT)
                sCurveNumericalEstimators(
                    box, a0, convexBelowInflection = false, inflection = 0.0,
                    eval = { x ->
                        circularBox(CircularFunction.ASIN, RealBox(x, x), step)
                            ?: RealBox(-halfPiBox.upper, halfPiBox.upper)
                    },
                    deriv = { x ->
                        reciprocalSlope(RealBox.ONE.minusOutward(RealBox.point(x).squareOutward()).sqrtOutward())
                    },
                )
            }
            NonlinearOperator.Acos -> {
                val box = args[0].intersect(RealBox.UNIT)
                sCurveNumericalEstimators(
                    box, a0, convexBelowInflection = true, inflection = 0.0,
                    eval = { x ->
                        circularBox(CircularFunction.ACOS, RealBox(x, x), step) ?: RealBox(0.0, piBox.upper)
                    },
                    deriv = { x ->
                        reciprocalSlope(RealBox.ONE.minusOutward(RealBox.point(x).squareOutward()).sqrtOutward())
                            .negate()
                    },
                )
            }
            NonlinearOperator.Atan -> sCurveNumericalEstimators(
                args[0], a0, convexBelowInflection = true, inflection = 0.0,
                eval = { x ->
                    circularBox(CircularFunction.ATAN, RealBox(x, x), step)
                        ?: RealBox(-halfPiBox.upper, halfPiBox.upper)
                },
                deriv = { x -> numericalReciprocalBox(RealBox.ONE.plusOutward(RealBox.point(x).squareOutward())) },
            )
            is NonlinearOperator.Atan2 -> atan2NumericalEstimators(op, args[0], args[1], anchor, step)
            NonlinearOperator.Sinh -> sCurveNumericalEstimators(
                args[0], a0, convexBelowInflection = false, inflection = 0.0,
                eval = { x -> numericalSinhPoint(x, step) },
                deriv = { x -> numericalCoshPoint(x, step) },
            )
            NonlinearOperator.Cosh -> convexNumericalEstimators(
                args[0], a0,
                eval = { x -> numericalCoshPoint(x, step) },
                deriv = { x -> numericalSinhPoint(x, step) },
            )
            NonlinearOperator.Tanh -> sCurveNumericalEstimators(
                args[0], a0, convexBelowInflection = true, inflection = 0.0,
                eval = { x -> numericalTanhPoint(x, step) },
                deriv = { x -> RealBox.ONE.minusOutward(numericalTanhPoint(x, step).squareOutward()) },
            )
            NonlinearOperator.Asinh -> sCurveNumericalEstimators(
                args[0], a0, convexBelowInflection = true, inflection = 0.0,
                eval = { x -> numericalAsinhBox(RealBox.point(x), step) },
                deriv = { x ->
                    numericalReciprocalBox(RealBox.ONE.plusOutward(RealBox.point(x).squareOutward()).sqrtOutward())
                },
            )
            NonlinearOperator.Acosh -> {
                val box = args[0].intersect(RealBox(1.0, Double.POSITIVE_INFINITY))
                concaveNumericalEstimators(
                    box, a0,
                    eval = { x -> numericalAcoshBox(RealBox.point(x), step) },
                    deriv = { x ->
                        reciprocalSlope(RealBox.point(x).squareOutward().minusOutward(RealBox.ONE).sqrtOutward())
                    },
                )
            }
            NonlinearOperator.Atanh -> {
                val box = args[0].intersect(RealBox.UNIT)
                sCurveNumericalEstimators(
                    box, a0, convexBelowInflection = false, inflection = 0.0,
                    eval = { x -> numericalAtanhBox(RealBox.point(x), step) },
                    deriv = { x -> reciprocalSlope(RealBox.ONE.minusOutward(RealBox.point(x).squareOutward())) },
                )
            }
            is NonlinearOperator.EuclideanNorm -> euclideanNormNumericalEstimators(args, anchor)
            NonlinearOperator.Abs -> {
                val box = args[0]
                val cuts = ArrayList<NumericalLinearCut>(3)
                cuts += NumericalLinearCut(intArrayOf(0), doubleArrayOf(1.0), -1.0, 0.0)
                cuts += NumericalLinearCut(intArrayOf(0), doubleArrayOf(-1.0), -1.0, 0.0)
                if (box.isBounded && !box.isPoint) {
                    addFiniteCut(cuts, convexSecantUpper(box.lower, box.upper, abs(box.lower), abs(box.upper)))
                }
                cuts
            }
            is NonlinearOperator.Minimum -> List(args.size) { i ->
                // y <= x_i  <=>  -x_i + y <= 0
                NumericalLinearCut(intArrayOf(i), doubleArrayOf(-1.0), 1.0, 0.0)
            }
            is NonlinearOperator.Maximum -> List(args.size) { i ->
                // y >= x_i  <=>  x_i - y <= 0
                NumericalLinearCut(intArrayOf(i), doubleArrayOf(1.0), -1.0, 0.0)
            }
        }
    }

    // -------------------------------------------------------------------------
    // 4. Forward interval evaluation (exact certified enclosures)
    // -------------------------------------------------------------------------

    @Suppress("CyclomaticComplexMethod")
    fun forwardExact(
        op: NonlinearOperator,
        args: List<ExactBox>,
        arithmetic: TranscendentalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): ExactBox {
        require(args.size == op.arity)
        if (args.any { it.isEmpty }) return ExactBox.EMPTY
        arithmetic.step()
        return when (op) {
            NonlinearOperator.Square -> arithmetic.exactBoxSquare(args[0])
            NonlinearOperator.Product -> arithmetic.exactBoxMul(args[0], args[1])
            NonlinearOperator.Reciprocal -> arithmetic.exactReciprocalBox(args[0])
            NonlinearOperator.Quotient -> arithmetic.exactQuotientBox(args[0], args[1])
            is NonlinearOperator.IntPower -> arithmetic.exactIntPowerBox(args[0], op.exponent)
            NonlinearOperator.Sqrt -> arithmetic.exactSqrtBox(args[0], terms)
            is NonlinearOperator.RationalPower -> arithmetic.exactRationalPowerBox(args[0], op.exponent, terms)
            is NonlinearOperator.SignedPower -> arithmetic.exactSignedPowerBox(args[0], op.exponent, terms)
            NonlinearOperator.VariablePower -> arithmetic.exactVariablePowerBox(args[0], args[1], terms)
            NonlinearOperator.Exp -> arithmetic.exactExpBox(args[0], terms)
            is NonlinearOperator.ExpBase -> arithmetic.exactExpBaseBox(args[0], op.base, terms)
            NonlinearOperator.Log -> arithmetic.exactLogBox(args[0], terms)
            is NonlinearOperator.LogBase -> arithmetic.exactLogBaseBox(args[0], op.base, terms)
            NonlinearOperator.Logistic -> arithmetic.exactLogisticBox(args[0], terms)
            NonlinearOperator.Sin -> args[0].toEnclosure()?.let { ExactBox.fromEnclosure(arithmetic.sin(it, terms)) }
                ?: ExactBox.UNIT
            NonlinearOperator.Cos -> args[0].toEnclosure()?.let { ExactBox.fromEnclosure(arithmetic.cos(it, terms)) }
                ?: ExactBox.UNIT
            NonlinearOperator.Tan -> arithmetic.exactTanBox(args[0], terms)
            NonlinearOperator.Asin -> {
                val dom = args[0].intersect(ExactBox.UNIT)
                if (dom.isEmpty) ExactBox.EMPTY
                else ExactBox.fromEnclosure(arithmetic.asin(checkNotNull(dom.toEnclosure()), terms))
            }
            NonlinearOperator.Acos -> {
                val dom = args[0].intersect(ExactBox.UNIT)
                if (dom.isEmpty) ExactBox.EMPTY
                else ExactBox.fromEnclosure(arithmetic.acos(checkNotNull(dom.toEnclosure()), terms))
            }
            NonlinearOperator.Atan -> {
                val halfPi = arithmetic.exactHalfPi(terms)
                increasingImage(args[0], halfPi.upper.negated(), halfPi.upper) {
                    arithmetic.atan(RationalEnclosure.point(it), terms)
                }
            }
            is NonlinearOperator.Atan2 -> arithmetic.exactAtan2Box(args[0], args[1], terms)
            NonlinearOperator.Sinh -> arithmetic.exactSinhBox(args[0], terms)
            NonlinearOperator.Cosh -> arithmetic.exactCoshBox(args[0], terms)
            NonlinearOperator.Tanh -> arithmetic.exactTanhBox(args[0], terms)
            NonlinearOperator.Asinh -> arithmetic.exactAsinhBox(args[0], terms)
            NonlinearOperator.Acosh -> arithmetic.exactAcoshBox(args[0], terms)
            NonlinearOperator.Atanh -> arithmetic.exactAtanhBox(args[0], terms)
            is NonlinearOperator.EuclideanNorm -> {
                var sumSq = ExactBox.ZERO
                for (arg in args) sumSq = arithmetic.exactBoxAdd(sumSq, arithmetic.exactBoxSquare(arg))
                arithmetic.exactSqrtBox(sumSq, terms)
            }
            NonlinearOperator.Abs -> ExactBox(args[0].nearestMagnitude(), args[0].farthestMagnitude())
            is NonlinearOperator.Minimum -> {
                var lo: BigFraction? = args[0].lower
                var hi: BigFraction? = args[0].upper
                for (i in 1 until args.size) {
                    val a = args[i]
                    lo = if (lo == null || a.lower == null) null else if (a.lower < lo) a.lower else lo
                    hi = when {
                        hi == null -> a.upper
                        a.upper == null -> hi
                        a.upper < hi -> a.upper
                        else -> hi
                    }
                }
                ExactBox(lo, hi)
            }
            is NonlinearOperator.Maximum -> {
                var lo: BigFraction? = args[0].lower
                var hi: BigFraction? = args[0].upper
                for (i in 1 until args.size) {
                    val a = args[i]
                    lo = when {
                        lo == null -> a.lower
                        a.lower == null -> lo
                        a.lower > lo -> a.lower
                        else -> lo
                    }
                    hi = if (hi == null || a.upper == null) null else if (a.upper > hi) a.upper else hi
                }
                ExactBox(lo, hi)
            }
        }
    }

    // -------------------------------------------------------------------------
    // 5. Backward bound propagation (exact); null signals empty/conflict.
    // -------------------------------------------------------------------------

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun backwardExact(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
        arithmetic: TranscendentalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): List<ExactBox>? {
        require(args.size == op.arity)
        if (image.isEmpty || args.any { it.isEmpty }) return null
        arithmetic.step()
        val updated: List<ExactBox> = when (op) {
            NonlinearOperator.Square -> {
                val y = image.intersect(ExactBox.NONNEGATIVE)
                if (y.isEmpty) return null
                val rHi = y.upper?.let { arithmetic.exactSqrtPoint(it, terms).upper }
                val rLo = y.lower?.takeIf { it.signum() > 0 }?.let { arithmetic.exactSqrtPoint(it, terms).lower }
                listOf(intersectExactSymmetricMagnitude(args[0], rLo, rHi))
            }
            NonlinearOperator.Product -> {
                val a = args[0]
                val b = args[1]
                val newA = if (b.hasStrictSign) {
                    a.intersect(arithmetic.exactQuotientBox(image, b))
                } else a
                val newB = if (newA.hasStrictSign) {
                    b.intersect(arithmetic.exactQuotientBox(image, newA))
                } else b
                listOf(newA, newB)
            }
            NonlinearOperator.Reciprocal -> {
                if (image.isPoint && image.lower == BigFraction.ZERO) return null
                listOf(args[0].intersect(arithmetic.exactReciprocalBox(image)))
            }
            NonlinearOperator.Quotient -> {
                val u = args[0]
                val v = args[1]
                if (v.isPoint && v.lower == BigFraction.ZERO) return null
                val newU = u.intersect(arithmetic.exactBoxMul(image, v))
                val newV = if (image.hasStrictSign) {
                    v.intersect(arithmetic.exactQuotientBox(newU, image))
                } else v
                if (newV.isPoint && newV.lower == BigFraction.ZERO) return null
                listOf(newU, newV)
            }
            is NonlinearOperator.IntPower ->
                listOf(backwardIntPowerExact(args[0], op.exponent, image, arithmetic, terms))
            NonlinearOperator.Sqrt -> {
                val y = image.intersect(ExactBox.NONNEGATIVE)
                if (y.isEmpty) return null
                listOf(args[0].intersect(ExactBox.NONNEGATIVE).intersect(arithmetic.exactBoxSquare(y)))
            }
            is NonlinearOperator.RationalPower ->
                listOf(backwardRationalPowerExact(args[0], op.exponent, image, arithmetic, terms))
            is NonlinearOperator.SignedPower -> {
                val invExp = op.exponent.reciprocal()
                listOf(args[0].intersect(arithmetic.exactSignedPowerBox(image, invExp, terms)))
            }
            NonlinearOperator.VariablePower -> backwardVariablePowerExact(args[0], args[1], image, arithmetic, terms)
            NonlinearOperator.Exp -> {
                if (image.upper != null && image.upper.signum() <= 0) return null
                listOf(args[0].intersect(arithmetic.exactLogBox(image, terms)))
            }
            is NonlinearOperator.ExpBase -> {
                if (image.upper != null && image.upper.signum() <= 0) return null
                if (op.base == BigFraction.ONE) {
                    if (BigFraction.ONE !in image) return null
                    listOf(args[0])
                } else {
                    listOf(args[0].intersect(arithmetic.exactLogBaseBox(image, op.base, terms)))
                }
            }
            NonlinearOperator.Log -> {
                listOf(backwardLogExact(args[0]) { arithmetic.exactExpBox(image, terms) } ?: return null)
            }
            is NonlinearOperator.LogBase -> {
                listOf(backwardLogExact(args[0]) { arithmetic.exactExpBaseBox(image, op.base, terms) } ?: return null)
            }
            NonlinearOperator.Logistic -> {
                val inv = arithmetic.exactLogisticInverse(image, terms)
                if (inv.isEmpty) return null
                listOf(args[0].intersect(inv))
            }
            NonlinearOperator.Sin, NonlinearOperator.Cos -> {
                if (image.intersect(ExactBox.UNIT).isEmpty) return null
                listOf(args[0])
            }
            NonlinearOperator.Tan -> listOf(args[0])
            NonlinearOperator.Asin -> {
                val halfPi = arithmetic.exactHalfPi(terms)
                val y = image.intersect(ExactBox(halfPi.upper.negated(), halfPi.upper))
                if (y.isEmpty) return null
                val sinY = y.toEnclosure()?.let { ExactBox.fromEnclosure(arithmetic.sin(it, terms)) } ?: ExactBox.UNIT
                listOf(args[0].intersect(ExactBox.UNIT).intersect(sinY))
            }
            NonlinearOperator.Acos -> {
                val piEnc = arithmetic.pi(terms)
                val y = image.intersect(ExactBox(BigFraction.ZERO, piEnc.upper))
                if (y.isEmpty) return null
                val cosY = y.toEnclosure()?.let { ExactBox.fromEnclosure(arithmetic.cos(it, terms)) } ?: ExactBox.UNIT
                listOf(args[0].intersect(ExactBox.UNIT).intersect(cosY))
            }
            NonlinearOperator.Atan -> {
                val halfPi = arithmetic.exactHalfPi(terms)
                if (image.upper != null && image.upper <= halfPi.upper.negated()) return null
                if (image.lower != null && image.lower >= halfPi.upper) return null
                val tightened = if (image.lower != null && image.upper != null &&
                    image.lower > halfPi.lower.negated() && image.upper < halfPi.lower
                ) {
                    args[0].intersect(arithmetic.exactTanBox(image, terms))
                } else args[0]
                listOf(tightened)
            }
            is NonlinearOperator.Atan2 -> {
                val piEnc = arithmetic.pi(terms)
                val y = image.intersect(ExactBox(piEnc.upper.negated(), piEnc.upper))
                if (y.isEmpty) return null
                val halfPi = arithmetic.multiply(piEnc, RationalEnclosure.point(BigFraction.of(1L, 2L)))
                var ord = args[0]
                var absBox = args[1]
                if (y.lower != null && y.lower.signum() > 0 && y.upper != null && y.upper < piEnc.lower) {
                    ord = ord.intersect(ExactBox.NONNEGATIVE)
                }
                if (y.upper != null && y.upper.signum() < 0 && y.lower != null && y.lower > piEnc.lower.negated()) {
                    ord = ord.intersect(ExactBox(null, BigFraction.ZERO))
                }
                if (y.lower != null && y.lower > halfPi.lower.negated() && y.upper != null && y.upper < halfPi.lower) {
                    absBox = absBox.intersect(ExactBox.NONNEGATIVE)
                }
                listOf(ord, absBox)
            }
            NonlinearOperator.Sinh -> listOf(args[0].intersect(arithmetic.exactAsinhBox(image, terms)))
            NonlinearOperator.Cosh -> {
                val y = image.intersect(ExactBox(BigFraction.ONE, null))
                if (y.isEmpty) return null
                val inv = arithmetic.exactAcoshBox(y, terms)
                listOf(intersectExactSymmetricMagnitude(args[0], inv.lower, inv.upper))
            }
            NonlinearOperator.Tanh -> {
                val inv = arithmetic.exactAtanhBox(image, terms)
                if (inv.isEmpty) return null
                listOf(args[0].intersect(inv))
            }
            NonlinearOperator.Asinh -> listOf(args[0].intersect(arithmetic.exactSinhBox(image, terms)))
            NonlinearOperator.Acosh -> {
                val y = image.intersect(ExactBox.NONNEGATIVE)
                if (y.isEmpty) return null
                listOf(args[0].intersect(ExactBox(BigFraction.ONE, null)).intersect(arithmetic.exactCoshBox(y, terms)))
            }
            NonlinearOperator.Atanh -> {
                val inv = arithmetic.exactTanhBox(image, terms)
                val t = args[0].intersect(inv)
                if (t.isEmpty || (t.upper != null && t.upper <= BigFraction.MINUS_ONE) ||
                    (t.lower != null && t.lower >= BigFraction.ONE)
                ) return null
                listOf(t)
            }
            is NonlinearOperator.EuclideanNorm -> {
                val y = image.intersect(ExactBox.NONNEGATIVE)
                if (y.isEmpty) return null
                val rHi = y.upper
                List(args.size) { i -> intersectExactSymmetricMagnitude(args[i], null, rHi) }
            }
            NonlinearOperator.Abs -> {
                val y = image.intersect(ExactBox.NONNEGATIVE)
                if (y.isEmpty) return null
                listOf(intersectExactSymmetricMagnitude(args[0], y.lower, y.upper))
            }
            is NonlinearOperator.Minimum -> {
                val out = MutableList(args.size) { i -> args[i].intersect(ExactBox(image.lower, null)) }
                val yHi = image.upper
                if (yHi == null) out
                else tightenOnlyAttaining(out, { it.lower == null || it.lower <= yHi }) {
                    it.intersect(ExactBox(null, yHi))
                } ?: return null
            }
            is NonlinearOperator.Maximum -> {
                val out = MutableList(args.size) { i -> args[i].intersect(ExactBox(null, image.upper)) }
                val yLo = image.lower
                if (yLo == null) out
                else tightenOnlyAttaining(out, { it.upper == null || it.upper >= yLo }) {
                    it.intersect(ExactBox(yLo, null))
                } ?: return null
            }
        }
        return if (updated.any { it.isEmpty }) null else updated
    }

    // -------------------------------------------------------------------------
    // 6. Linear estimators (exact certified rational cuts)
    // -------------------------------------------------------------------------

    @Suppress("CyclomaticComplexMethod", "LongMethod")
    fun estimatorsExact(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
        anchor: List<BigFraction>? = null,
        arithmetic: TranscendentalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
        roundCoefficients: Boolean = true,
    ): List<ExactLinearCut> {
        require(args.size == op.arity)
        if (args.any { it.isEmpty } || image.isEmpty) return emptyList()
        arithmetic.step()
        val a0 = anchor?.getOrNull(0)
        return when (op) {
            NonlinearOperator.Square -> {
                val box = args[0]
                val cuts = ArrayList<ExactLinearCut>(5)
                fun addSq(at: BigFraction) {
                    val s = arithmetic.add(at, at)
                    val rhs = arithmetic.multiply(at, at)
                    if (s.fitsExactLp() && rhs.fitsExactLp()) {
                        cuts += ExactLinearCut(intArrayOf(0), listOf(s), BigFraction.MINUS_ONE, rhs)
                    }
                }
                addSq(BigFraction.ZERO)
                box.lower?.takeIf { !it.isZero }?.let(::addSq)
                box.upper?.takeIf { !it.isZero && it != box.lower }?.let(::addSq)
                a0?.let(::addSq)
                if (box.isBounded && !box.isPoint) {
                    val lo = checkNotNull(box.lower)
                    val hi = checkNotNull(box.upper)
                    val slope = arithmetic.add(lo, hi)
                    val rhs = arithmetic.multiply(lo, hi).negated()
                    if (slope.fitsExactLp() && rhs.fitsExactLp()) {
                        cuts += ExactLinearCut(intArrayOf(0), listOf(slope.negated()), BigFraction.ONE, rhs)
                    }
                }
                cuts
            }
            NonlinearOperator.Product -> arithmetic.exactProductEstimators(args[0], args[1])
            NonlinearOperator.Reciprocal -> {
                val box = args[0]
                val eval: (BigFraction) -> RationalEnclosure = { x ->
                    RationalEnclosure.point(arithmetic.divide(BigFraction.ONE, x))
                }
                val deriv: (BigFraction) -> RationalEnclosure = { x ->
                    RationalEnclosure.point(arithmetic.divide(BigFraction.MINUS_ONE, arithmetic.multiply(x, x)))
                }
                when {
                    box.lower != null && box.lower.signum() > 0 ->
                        arithmetic.exactConvexEstimators(box, a0, eval, deriv)
                    box.upper != null && box.upper.signum() < 0 ->
                        arithmetic.exactConcaveEstimators(box, a0, eval, deriv)
                    else -> emptyList()
                }
            }
            NonlinearOperator.Quotient -> arithmetic.exactQuotientEstimators(args[0], args[1], image)
            is NonlinearOperator.IntPower -> exactIntPowerEstimators(args[0], op.exponent, a0, arithmetic)
            NonlinearOperator.Sqrt -> {
                val box = args[0].intersect(ExactBox.NONNEGATIVE)
                val enc = box.toEnclosure() ?: return emptyList()
                if (enc.isPoint) return emptyList()
                if (enc.lower.signum() <= 0) {
                    // Secant lower bound is valid even at 0 (enc.upper > 0 since !enc.isPoint).
                    val hiRoot = arithmetic.exactSqrtPoint(enc.upper, terms)
                    val slope = arithmetic.divide(hiRoot.lower, enc.upper)
                    listOfNotNull(arithmetic.exactBoundedLine(enc, slope, BigFraction.ZERO, upper = false))
                } else {
                    arithmetic.exactConcaveEstimators(
                        box, a0,
                        eval = { x -> arithmetic.exactSqrtPoint(x, terms) },
                        deriv = { x ->
                            val r = arithmetic.exactSqrtPoint(x, terms)
                            val two = RationalEnclosure.point(BigFraction.ofLong(2L))
                            arithmetic.reciprocal(arithmetic.multiply(r, two))
                        },
                    )
                }
            }
            is NonlinearOperator.RationalPower ->
                exactRationalPowerEstimators(args[0], op.exponent, a0, arithmetic, terms)
            is NonlinearOperator.SignedPower -> exactSignedPowerEstimators(args[0], op.exponent, a0, arithmetic, terms)
            NonlinearOperator.VariablePower -> exactVariablePowerEstimators(args[0], args[1], anchor, arithmetic, terms)
            NonlinearOperator.Exp -> {
                val cuts = ArrayList<ExactLinearCut>(3)
                // Global supporting line exp(x) >= x + 1
                cuts +=
                    ExactLinearCut(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.MINUS_ONE)
                if (args[0].toEnclosure() != null) {
                    addExactRelaxationCuts(cuts, args[0], a0, arithmetic, roundCoefficients) { d, at ->
                        arithmetic.expRelaxation(d, at, terms)
                    }
                } else if (a0 != null) {
                    addUnboundedExpTangent(cuts, a0, arithmetic, terms)
                }
                cuts
            }
            is NonlinearOperator.ExpBase -> {
                if (op.base == BigFraction.ONE) {
                    resultIsOneExact()
                } else {
                    val lnBase = arithmetic.log(RationalEnclosure.point(op.base), terms)
                    arithmetic.exactConvexEstimators(
                        args[0], a0,
                        eval = { x -> arithmetic.exp(arithmetic.multiply(RationalEnclosure.point(x), lnBase), terms) },
                        deriv = { x ->
                            arithmetic.multiply(
                                lnBase,
                                arithmetic.exp(arithmetic.multiply(RationalEnclosure.point(x), lnBase), terms),
                            )
                        },
                    )
                }
            }
            NonlinearOperator.Log -> {
                val cuts = ArrayList<ExactLinearCut>(3)
                // Global supporting line log(x) <= x - 1
                cuts +=
                    ExactLinearCut(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ONE, BigFraction.MINUS_ONE)
                val domain = args[0].toEnclosure()
                if (domain != null && domain.lower.signum() > 0) {
                    addExactRelaxationCuts(cuts, args[0], a0, arithmetic, roundCoefficients) { d, at ->
                        arithmetic.logRelaxation(d, at, terms)
                    }
                } else if (a0 != null && a0.signum() > 0) {
                    addUnboundedLogTangent(cuts, a0, arithmetic, terms)
                }
                cuts
            }
            is NonlinearOperator.LogBase -> {
                val domain = args[0].toEnclosure()
                if (domain == null || domain.isPoint || domain.lower.signum() <= 0) emptyList()
                else {
                    val lnBase = arithmetic.log(RationalEnclosure.point(op.base), terms)
                    val invLnBase = arithmetic.reciprocal(lnBase)
                    val concave = op.base > BigFraction.ONE
                    val eval: (BigFraction) -> RationalEnclosure = { x ->
                        arithmetic.multiply(arithmetic.log(RationalEnclosure.point(x), terms), invLnBase)
                    }
                    val deriv: (BigFraction) -> RationalEnclosure = { x ->
                        arithmetic.multiply(RationalEnclosure.point(arithmetic.divide(BigFraction.ONE, x)), invLnBase)
                    }
                    if (concave) arithmetic.exactConcaveEstimators(args[0], a0, eval, deriv)
                    else arithmetic.exactConvexEstimators(args[0], a0, eval, deriv)
                }
            }
            NonlinearOperator.Logistic -> arithmetic.exactSCurveEstimators(
                args[0], a0, convexBelowZero = true,
                eval = { x -> arithmetic.logistic(RationalEnclosure.point(x), terms) },
                deriv = { x ->
                    val s = arithmetic.logistic(RationalEnclosure.point(x), terms)
                    val oneMinusS = arithmetic.add(RationalEnclosure.point(BigFraction.ONE), arithmetic.negate(s))
                    arithmetic.multiply(s, oneMinusS)
                },
            )
            NonlinearOperator.Sin -> buildList(2) {
                addExactRelaxationCuts(this, args[0], a0, arithmetic, roundCoefficients) { d, at ->
                    arithmetic.trigRelaxation(d, at, terms, cosine = false)
                }
            }
            NonlinearOperator.Cos -> buildList(2) {
                addExactRelaxationCuts(this, args[0], a0, arithmetic, roundCoefficients) { d, at ->
                    arithmetic.trigRelaxation(d, at, terms, cosine = true)
                }
            }
            NonlinearOperator.Tan -> {
                val domain = args[0].toEnclosure() ?: return emptyList()
                if (domain.isPoint) emptyList()
                else {
                    val cosEnc = arithmetic.cos(domain, terms)
                    if (cosEnc.contains(BigFraction.ZERO)) emptyList()
                    else {
                        val cosSq = arithmetic.multiply(cosEnc, cosEnc)
                        val derivRange = arithmetic.reciprocal(cosSq)
                        arithmetic.exactMvtStripEstimators(args[0], a0, derivRange) { x ->
                            arithmetic.multiply(
                                arithmetic.sin(RationalEnclosure.point(x), terms),
                                arithmetic.reciprocal(arithmetic.cos(RationalEnclosure.point(x), terms)),
                            )
                        }
                    }
                }
            }
            NonlinearOperator.Asin -> {
                val box = args[0].intersect(ExactBox.UNIT)
                val enc = box.toEnclosure() ?: return emptyList()
                if (enc.lower <= BigFraction.MINUS_ONE || enc.upper >= BigFraction.ONE) emptyList()
                else arithmetic.exactSCurveEstimators(
                    box, a0, convexBelowZero = false,
                    eval = { x -> arithmetic.asin(RationalEnclosure.point(x), terms) },
                    deriv = { x ->
                        val oneMinus = arithmetic.add(BigFraction.ONE, arithmetic.multiply(x, x).negated())
                        arithmetic.reciprocal(arithmetic.exactSqrtPoint(oneMinus, terms))
                    },
                )
            }
            NonlinearOperator.Acos -> {
                val box = args[0].intersect(ExactBox.UNIT)
                val enc = box.toEnclosure() ?: return emptyList()
                if (enc.lower <= BigFraction.MINUS_ONE || enc.upper >= BigFraction.ONE) emptyList()
                else arithmetic.exactSCurveEstimators(
                    box, a0, convexBelowZero = true,
                    eval = { x -> arithmetic.acos(RationalEnclosure.point(x), terms) },
                    deriv = { x ->
                        val oneMinus = arithmetic.add(BigFraction.ONE, arithmetic.multiply(x, x).negated())
                        arithmetic.negate(arithmetic.reciprocal(arithmetic.exactSqrtPoint(oneMinus, terms)))
                    },
                )
            }
            NonlinearOperator.Atan -> buildList(2) {
                addExactRelaxationCuts(this, args[0], a0, arithmetic, roundCoefficients) { d, at ->
                    arithmetic.atanRelaxation(d, at, terms)
                }
            }
            is NonlinearOperator.Atan2 -> exactAtan2Estimators(args[0], args[1], anchor, arithmetic, terms)
            NonlinearOperator.Sinh -> arithmetic.exactSCurveEstimators(
                args[0], a0, convexBelowZero = false,
                eval = { x -> arithmetic.exactSinhPoint(x, terms) },
                deriv = { x -> arithmetic.exactCoshPoint(x, terms) },
            )
            NonlinearOperator.Cosh -> arithmetic.exactConvexEstimators(
                args[0], a0,
                eval = { x -> arithmetic.exactCoshPoint(x, terms) },
                deriv = { x -> arithmetic.exactSinhPoint(x, terms) },
            )
            NonlinearOperator.Tanh -> arithmetic.exactSCurveEstimators(
                args[0], a0, convexBelowZero = true,
                eval = { x -> arithmetic.exactTanhPoint(x, terms) },
                deriv = { x ->
                    val t = arithmetic.exactTanhPoint(x, terms)
                    val tSq = arithmetic.multiply(t, t)
                    arithmetic.add(RationalEnclosure.point(BigFraction.ONE), arithmetic.negate(tSq))
                },
            )
            NonlinearOperator.Asinh -> arithmetic.exactSCurveEstimators(
                args[0], a0, convexBelowZero = true,
                eval = { x -> arithmetic.exactAsinhPoint(x, terms) },
                deriv = { x ->
                    val sum = arithmetic.add(arithmetic.multiply(x, x), BigFraction.ONE)
                    arithmetic.reciprocal(arithmetic.exactSqrtPoint(sum, terms))
                },
            )
            NonlinearOperator.Acosh -> {
                val box = args[0].intersect(ExactBox(BigFraction.ONE, null))
                val enc = box.toEnclosure() ?: return emptyList()
                if (enc.lower <= BigFraction.ONE) emptyList()
                else arithmetic.exactConcaveEstimators(
                    box, a0,
                    eval = { x -> arithmetic.exactAcoshPoint(x, terms) },
                    deriv = { x ->
                        val diff = arithmetic.add(arithmetic.multiply(x, x), BigFraction.MINUS_ONE)
                        arithmetic.reciprocal(arithmetic.exactSqrtPoint(diff, terms))
                    },
                )
            }
            NonlinearOperator.Atanh -> {
                val box = args[0].intersect(ExactBox.UNIT)
                val enc = box.toEnclosure() ?: return emptyList()
                if (enc.lower <= BigFraction.MINUS_ONE || enc.upper >= BigFraction.ONE) emptyList()
                else arithmetic.exactSCurveEstimators(
                    box, a0, convexBelowZero = false,
                    eval = { x -> arithmetic.exactAtanhPoint(x, terms) },
                    deriv = { x ->
                        val oneMinus = arithmetic.add(BigFraction.ONE, arithmetic.multiply(x, x).negated())
                        RationalEnclosure.point(arithmetic.divide(BigFraction.ONE, oneMinus))
                    },
                )
            }
            is NonlinearOperator.EuclideanNorm -> {
                val cuts = ArrayList<ExactLinearCut>(2 * args.size + 1)
                for (i in args.indices) {
                    cuts +=
                        ExactLinearCut(intArrayOf(i), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.ZERO)
                    cuts += ExactLinearCut(
                        intArrayOf(i),
                        listOf(BigFraction.MINUS_ONE),
                        BigFraction.MINUS_ONE,
                        BigFraction.ZERO,
                    )
                }
                val signCoeffs = ArrayList<BigFraction>(args.size)
                var allSignDef = true
                for (a in args) {
                    when {
                        a.lower != null && a.lower.signum() >= 0 -> signCoeffs += BigFraction.MINUS_ONE
                        a.upper != null && a.upper.signum() <= 0 -> signCoeffs += BigFraction.ONE
                        else -> allSignDef = false
                    }
                }
                if (allSignDef) {
                    cuts += ExactLinearCut(IntArray(args.size) { it }, signCoeffs, BigFraction.ONE, BigFraction.ZERO)
                }
                cuts
            }
            NonlinearOperator.Abs -> {
                val cuts = ArrayList<ExactLinearCut>(3)
                cuts += ExactLinearCut(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.ZERO)
                cuts += ExactLinearCut(
                    intArrayOf(0),
                    listOf(BigFraction.MINUS_ONE),
                    BigFraction.MINUS_ONE,
                    BigFraction.ZERO,
                )
                val enc = args[0].toEnclosure()
                if (enc != null && !enc.isPoint) {
                    val fLo = if (enc.lower.signum() < 0) enc.lower.negated() else enc.lower
                    val fHi = if (enc.upper.signum() < 0) enc.upper.negated() else enc.upper
                    val df = arithmetic.add(fHi, fLo.negated())
                    val dx = arithmetic.add(enc.upper, enc.lower.negated())
                    val slope = arithmetic.divide(df, dx)
                    val intercept = arithmetic.add(fLo, arithmetic.multiply(slope, enc.lower).negated())
                    arithmetic.exactBoundedLine(enc, slope, intercept, upper = true)?.let(cuts::add)
                }
                cuts
            }
            is NonlinearOperator.Minimum -> List(args.size) { i ->
                ExactLinearCut(intArrayOf(i), listOf(BigFraction.MINUS_ONE), BigFraction.ONE, BigFraction.ZERO)
            }
            is NonlinearOperator.Maximum -> List(args.size) { i ->
                ExactLinearCut(intArrayOf(i), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.ZERO)
            }
        }
    }

    // -------------------------------------------------------------------------
    // Private helpers for backward propagation & specialized estimators
    // -------------------------------------------------------------------------

    private fun circularBox(function: CircularFunction, box: RealBox, step: () -> Unit): RealBox? =
        circularImage(function, box.lower, box.upper, step)?.let(RealBox::fromFloatInterval)

    private fun unitDomainBox(function: CircularFunction, box: RealBox, step: () -> Unit): RealBox {
        val domain = box.intersect(RealBox.UNIT)
        return if (domain.isEmpty) RealBox.EMPTY else circularBox(function, domain, step) ?: RealBox.EMPTY
    }

    private fun waveNumericalEstimators(
        function: CircularFunction,
        box: RealBox,
        anchor: Double?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (!box.isBounded || box.isPoint) return emptyList()
        val slope = if (function == CircularFunction.SIN) circularBox(CircularFunction.COS, box, step)
        else circularBox(CircularFunction.SIN, box, step)?.negate()
        return mvtStripNumericalEstimators(box, anchor, slope ?: RealBox.UNIT) { x ->
            circularBox(function, RealBox(x, x), step) ?: RealBox.UNIT
        }
    }

    // The slope is infinite at an endpoint where the denominator reaches zero.
    private fun reciprocalSlope(denominator: RealBox): RealBox =
        if (denominator.lower <= 0.0) RealBox(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
        else numericalReciprocalBox(denominator)

    // One operand of an extremum attains the image, so the last operand that still can carries the image's far bound.
    // The caller rejects an empty operand; null when no operand can attain the image.
    private inline fun <T> tightenOnlyAttaining(
        operands: MutableList<T>,
        attains: (T) -> Boolean,
        tighten: (T) -> T,
    ): List<T>? {
        var eligible = -1
        var count = 0
        for (i in operands.indices) {
            if (attains(operands[i])) {
                eligible = i
                count++
            }
        }
        if (count == 1) operands[eligible] = tighten(operands[eligible])
        return operands.takeIf { count > 0 }
    }

    private fun resultIsOneNumerical() = listOf(
        NumericalLinearCut(intArrayOf(), doubleArrayOf(), 1.0, 1.0),
        NumericalLinearCut(intArrayOf(), doubleArrayOf(), -1.0, -1.0),
    )

    private fun resultIsOneExact() = listOf(
        ExactLinearCut(intArrayOf(), emptyList(), BigFraction.ONE, BigFraction.ONE),
        ExactLinearCut(intArrayOf(), emptyList(), BigFraction.MINUS_ONE, BigFraction.MINUS_ONE),
    )

    private fun intersectSymmetricMagnitude(box: RealBox, rLo: Double, rHi: Double): RealBox {
        val pos = box.intersect(RealBox(rLo, rHi))
        val neg = box.intersect(RealBox(-rHi, -rLo))
        return pos.hull(neg)
    }

    private fun intersectExactSymmetricMagnitude(box: ExactBox, rLo: BigFraction?, rHi: BigFraction?): ExactBox {
        val pos = box.intersect(ExactBox(rLo ?: BigFraction.ZERO, rHi))
        val neg = box.intersect(ExactBox(rHi?.negated(), rLo?.negated() ?: BigFraction.ZERO))
        return pos.hull(neg)
    }

    // The part of a logarithm's argument in `preimage`, or null when no positive value is left.
    private inline fun backwardLogNumerical(arg: RealBox, preimage: () -> RealBox): RealBox? {
        val base = arg.intersect(RealBox.NONNEGATIVE)
        if (base.isEmpty || base.upper <= 0.0) return null
        return base.intersect(preimage()).takeUnless { it.isEmpty || it.upper <= 0.0 }
    }

    private inline fun backwardLogExact(arg: ExactBox, preimage: () -> ExactBox): ExactBox? {
        val base = arg.intersect(ExactBox.NONNEGATIVE)
        if (base.isEmpty || (base.upper != null && base.upper.signum() <= 0)) return null
        return base.intersect(preimage()).takeUnless { it.isEmpty || (it.upper != null && it.upper.signum() <= 0) }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun backwardProductOperand(target: RealBox, other: RealBox, image: RealBox): RealBox = when {
        other.lower > 0.0 || other.upper < 0.0 -> target.intersect(numericalQuotientBox(image, other))
        other.isPoint && other.lower == 0.0 -> if (0.0 in image) target else RealBox.EMPTY
        other.lower == 0.0 && other.upper > 0.0 && image.lower > 0.0 ->
            target.intersect(RealBox(endpointQuotient(image.lower, other.upper).lower, Double.POSITIVE_INFINITY))
        other.lower == 0.0 && other.upper > 0.0 && image.upper < 0.0 ->
            target.intersect(RealBox(Double.NEGATIVE_INFINITY, endpointQuotient(image.upper, other.upper).upper))
        other.upper == 0.0 && other.lower < 0.0 && image.lower > 0.0 ->
            target.intersect(RealBox(Double.NEGATIVE_INFINITY, endpointQuotient(image.lower, other.lower).upper))
        other.upper == 0.0 && other.lower < 0.0 && image.upper < 0.0 ->
            target.intersect(RealBox(endpointQuotient(image.upper, other.lower).lower, Double.POSITIVE_INFINITY))
        else -> target
    }

    private fun endpointQuotient(image: Double, other: Double): RealBox =
        if (other.isFinite()) numericalQuotientBox(RealBox.point(image), RealBox.point(other)) else RealBox.ZERO

    private fun backwardIntPowerNumerical(arg: RealBox, exponent: Int, image: RealBox, step: () -> Unit): RealBox {
        if (exponent == 0) return if (1.0 in image) arg else RealBox.EMPTY
        if (exponent == 1) return arg.intersect(image)
        if (exponent < 0) {
            if (image.isPoint && image.lower == 0.0) return RealBox.EMPTY
            val invImg = numericalReciprocalBox(image)
            return if (exponent == Int.MIN_VALUE) arg else backwardIntPowerNumerical(arg, -exponent, invImg, step)
        }
        val even = (exponent and 1) == 0
        return if (even) {
            val y = image.intersect(RealBox.NONNEGATIVE)
            if (y.isEmpty) return RealBox.EMPTY
            val rHi = if (y.upper.isFinite()) numericalPositiveNthRoot(y.upper, exponent, upper = true, step)
            else Double.POSITIVE_INFINITY
            val rLo = if (y.lower > 0.0) numericalPositiveNthRoot(y.lower, exponent, upper = false, step) else 0.0
            intersectSymmetricMagnitude(arg, rLo, rHi)
        } else {
            val lo = when {
                !image.lower.isFinite() -> image.lower
                image.lower >= 0.0 -> numericalPositiveNthRoot(image.lower, exponent, upper = false, step)
                else -> -numericalPositiveNthRoot(-image.lower, exponent, upper = true, step)
            }
            val hi = when {
                !image.upper.isFinite() -> image.upper
                image.upper >= 0.0 -> numericalPositiveNthRoot(image.upper, exponent, upper = true, step)
                else -> -numericalPositiveNthRoot(-image.upper, exponent, upper = false, step)
            }
            arg.intersect(RealBox(lo, hi))
        }
    }

    private fun backwardRationalPowerNumerical(
        arg: RealBox,
        exponent: BigFraction,
        image: RealBox,
        step: () -> Unit,
    ): RealBox {
        if (exponent.isZero) return if (1.0 in image) arg else RealBox.EMPTY
        exponent.toIntExactOrNull()?.let { return backwardIntPowerNumerical(arg, it, image, step) }
        val y = image.intersect(RealBox.NONNEGATIVE)
        if (y.isEmpty) return RealBox.EMPTY
        val base = arg.intersect(RealBox.NONNEGATIVE)
        if (base.isEmpty || (exponent.signum() < 0 && base.upper <= 0.0)) return RealBox.EMPTY
        val invExp = exponent.reciprocal()
        val preimage = numericalRationalPowerBox(y, invExp, step)
        return base.intersect(preimage)
    }

    private fun backwardVariablePowerNumerical(
        base: RealBox,
        exp: RealBox,
        image: RealBox,
        step: () -> Unit,
    ): List<RealBox> {
        var newBase = base
        var newExp = exp
        val posImg = image.intersect(RealBox.NONNEGATIVE)
        if (newBase.lower > 0.0 && !posImg.isEmpty && posImg.upper > 0.0) {
            val lnY = numericalLogBox(posImg, step)
            val lnX = numericalLogBox(newBase, step)
            if (lnX.lower > 0.0 || lnX.upper < 0.0) {
                newExp = newExp.intersect(numericalQuotientBox(lnY, lnX))
            }
            if (newExp.lower > 0.0 || newExp.upper < 0.0) {
                val targetLnX = numericalQuotientBox(lnY, newExp)
                newBase = newBase.intersect(numericalExpBox(targetLnX, step))
            }
        }
        return listOf(newBase, newExp)
    }

    private fun backwardAtan2Numerical(
        ord: RealBox,
        absBox: RealBox,
        image: RealBox,
        step: () -> Unit,
    ): List<RealBox> {
        val y = image.intersect(RealBox(-piBox.upper, piBox.upper))
        if (y.isEmpty) return listOf(RealBox.EMPTY, RealBox.EMPTY)
        var newOrd = ord
        var newAbs = absBox
        if (y.lower > 0.0 && y.upper < piBox.lower) newOrd = newOrd.intersect(RealBox.NONNEGATIVE)
        if (y.upper < 0.0 && y.lower > -piBox.lower) newOrd = newOrd.intersect(RealBox(Double.NEGATIVE_INFINITY, 0.0))
        if (y.lower > -halfPiBox.lower && y.upper < halfPiBox.lower) {
            newAbs = newAbs.intersect(RealBox.NONNEGATIVE)
            if (newAbs.lower > 0.0) {
                val tanY = circularBox(CircularFunction.TAN, y, step)
                if (tanY != null) {
                    newOrd = newOrd.intersect(newAbs.timesOutward(tanY))
                    if (tanY.lower > 0.0 || tanY.upper < 0.0) {
                        newAbs = newAbs.intersect(numericalQuotientBox(newOrd, tanY))
                    }
                }
            }
        }
        if (y.lower > halfPiBox.upper || y.upper < -halfPiBox.upper) {
            newAbs = newAbs.intersect(RealBox(Double.NEGATIVE_INFINITY, 0.0))
        }
        return listOf(newOrd, newAbs)
    }

    private fun intPowerNumericalEstimators(
        box: RealBox,
        exponent: Int,
        anchor: Double?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (box.isEmpty || box.isPoint) return emptyList()
        if (exponent == 0) {
            return resultIsOneNumerical()
        }
        if (exponent == 1) {
            return listOf(
                NumericalLinearCut(intArrayOf(0), doubleArrayOf(1.0), -1.0, 0.0),
                NumericalLinearCut(intArrayOf(0), doubleArrayOf(-1.0), 1.0, 0.0),
            )
        }
        val eval: (Double) -> RealBox = { x -> numericalIntPowerPoint(x, exponent, step) }
        val deriv: (Double) -> RealBox = { x ->
            val powerPrev = if (exponent == Int.MIN_VALUE) {
                numericalQuotientBox(numericalIntPowerPoint(x, Int.MIN_VALUE, step), RealBox.point(x))
            } else {
                numericalIntPowerPoint(x, exponent - 1, step)
            }
            RealBox.point(exponent.toDouble()).timesOutward(powerPrev)
        }
        return when {
            exponent > 0 && (exponent and 1) == 0 -> convexNumericalEstimators(box, anchor, eval, deriv)
            exponent > 0 -> sCurveNumericalEstimators(box, anchor, convexBelowInflection = false, 0.0, eval, deriv)
            box.lower > 0.0 -> convexNumericalEstimators(box, anchor, eval, deriv)
            box.upper < 0.0 -> if ((exponent and 1) == 0) convexNumericalEstimators(box, anchor, eval, deriv)
            else concaveNumericalEstimators(box, anchor, eval, deriv)
            else -> emptyList()
        }
    }

    private fun rationalPowerNumericalEstimators(
        box: RealBox,
        exponent: BigFraction,
        anchor: Double?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (exponent.isInteger) {
            exponent.toIntExactOrNull()?.let { return intPowerNumericalEstimators(box, it, anchor, step) }
            if (box.lower < 0.0) return emptyList()
        }
        val valid = box.intersect(RealBox.NONNEGATIVE)
        if (valid.isEmpty || valid.isPoint) return emptyList()
        val expBox = exponent.outwardRealBox()
        val eval: (Double) -> RealBox = { x -> numericalRationalPowerBox(RealBox.point(x), exponent, step) }
        val deriv: (Double) -> RealBox = { x ->
            if (x <= 0.0) {
                when {
                    exponent > BigFraction.ONE -> RealBox.ZERO
                    exponent.signum() > 0 -> RealBox(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
                    else -> RealBox(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY)
                }
            } else {
                expBox.timesOutward(numericalRationalPowerBox(RealBox.point(x), exponent - BigFraction.ONE, step))
            }
        }
        return when {
            exponent > BigFraction.ONE -> convexNumericalEstimators(valid, anchor, eval, deriv)
            exponent.signum() > 0 -> concaveNumericalEstimators(valid, anchor, eval, deriv)
            valid.lower > 0.0 -> convexNumericalEstimators(valid, anchor, eval, deriv)
            else -> emptyList()
        }
    }

    private fun signedPowerNumericalEstimators(
        box: RealBox,
        exponent: BigFraction,
        anchor: Double?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (box.isEmpty || box.isPoint) return emptyList()
        val expBox = exponent.outwardRealBox()
        val eval: (Double) -> RealBox = { x -> numericalSignedPowerPoint(x, exponent, step) }
        val deriv: (Double) -> RealBox = { x ->
            val a = abs(x)
            if (a == 0.0) {
                if (exponent > BigFraction.ONE) RealBox.ZERO
                else if (exponent == BigFraction.ONE) RealBox.ONE
                else RealBox(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
            } else {
                expBox.timesOutward(numericalRationalPowerBox(RealBox.point(a), exponent - BigFraction.ONE, step))
            }
        }
        return sCurveNumericalEstimators(
            box,
            anchor,
            convexBelowInflection = exponent < BigFraction.ONE,
            inflection = 0.0,
            eval = eval,
            deriv = deriv,
        )
    }

    private fun variablePowerNumericalEstimators(
        base: RealBox,
        exp: RealBox,
        anchor: DoubleArray?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (exp.isPoint && exp.lower.isFinite()) {
            val exactExp = BigFraction.ofDouble(exp.lower) ?: return emptyList()
            return rationalPowerNumericalEstimators(base, exactExp, anchor?.getOrNull(0), step)
        }
        if (base.isPoint && base.lower > 0.0 && base.lower.isFinite()) {
            val exactBase = BigFraction.ofDouble(base.lower) ?: return emptyList()
            return expBaseNumericalEstimators(exp, exactBase, anchor?.getOrNull(1), step).map { cut ->
                NumericalLinearCut(IntArray(cut.argIndices.size) {
                    1
                }, cut.argCoeffs, cut.resultCoeff, cut.rhs, cut.strict)
            }
        }
        if (!base.isBounded || !exp.isBounded || base.lower <= 0.0) return emptyList()
        val xa = anchor?.getOrNull(0)?.takeIf { it.isFinite() && it in base } ?: (0.5 * base.lower + 0.5 * base.upper)
        val za = anchor?.getOrNull(1)?.takeIf { it.isFinite() && it in exp } ?: (0.5 * exp.lower + 0.5 * exp.upper)
        val fAt = numericalVariablePowerBox(RealBox.point(xa), RealBox.point(za), step)
        val fBox = numericalVariablePowerBox(base, exp, step)
        val lnX = numericalLogBox(base, step)
        if (!fAt.isBounded || !fBox.isBounded || !lnX.isBounded) return emptyList()
        val dfDx = exp.timesOutward(fBox).timesOutward(numericalReciprocalBox(base))
        val dfDz = fBox.timesOutward(lnX)
        return bivariateMvtEstimators(base, exp, xa, za, fAt, dfDx, dfDz)
    }

    private fun expNumericalEstimators(box: RealBox, anchor: Double?, step: () -> Unit): List<NumericalLinearCut> {
        val cuts = ArrayList<NumericalLinearCut>(5)
        fun addExpTan(at: Double) {
            if (!at.isFinite()) return
            val slope = numericalExponential(at, step).lower
            if (slope <= 0.0 || !slope.isFinite()) return
            val rhs = if (at == 0.0) -slope else productUpper(slope, (at - 1.0).nextUp())
            addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0), doubleArrayOf(slope), -1.0, rhs))
        }
        addExpTan(0.0)
        if (box.lower.isFinite() && box.lower != 0.0) addExpTan(box.lower)
        if (box.upper.isFinite() && box.upper != 0.0 && box.upper != box.lower) addExpTan(box.upper)
        if (anchor != null && anchor.isFinite()) addExpTan(anchor)
        if (box.isBounded && !box.isPoint) {
            val fLo = numericalExponential(box.lower, step).upper
            val fHi = numericalExponential(box.upper, step).upper
            addFiniteCut(cuts, convexSecantUpper(box.lower, box.upper, fLo, fHi))
        }
        return cuts
    }

    private fun expBaseNumericalEstimators(
        box: RealBox,
        base: BigFraction,
        anchor: Double?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (base == BigFraction.ONE) {
            return resultIsOneNumerical()
        }
        val lnBase = numericalLogBox(base.outwardRealBox(), step)
        if (!lnBase.isBounded) return emptyList()
        return convexNumericalEstimators(
            box, anchor,
            eval = { x -> numericalExpBaseBox(RealBox.point(x), base, step) },
            deriv = { x -> lnBase.timesOutward(numericalExpBaseBox(RealBox.point(x), base, step)) },
        )
    }

    private fun logNumericalEstimators(box: RealBox, anchor: Double?, step: () -> Unit): List<NumericalLinearCut> {
        val valid = box.intersect(RealBox.NONNEGATIVE)
        if (valid.isEmpty || valid.upper <= 0.0) return emptyList()
        val cuts = ArrayList<NumericalLinearCut>(5)
        // Global tangent at 1: log(x) <= x - 1  <=>  -x + y <= -1
        cuts += NumericalLinearCut(intArrayOf(0), doubleArrayOf(-1.0), 1.0, -1.0)
        fun addLogTan(at: Double) {
            if (!at.isFinite() || at <= 0.0) return
            val yHi = numericalLogBox(RealBox.point(at), step).upper
            val slope = divideUpper(1.0, at) // Since x >= 0, (1/at).nextUp() * x >= x / at everywhere on x > 0!
            val intercept = (yHi - 1.0).nextUp()
            addFiniteCut(cuts, unaryUpperCut(slope, intercept))
        }
        if (valid.lower > 0.0 && valid.lower.isFinite()) addLogTan(valid.lower)
        if (valid.upper.isFinite()) addLogTan(valid.upper)
        if (anchor != null && anchor > 0.0 && anchor.isFinite()) addLogTan(anchor)
        if (valid.isBounded && valid.lower > 0.0 && !valid.isPoint) {
            val fLo = numericalLogBox(RealBox.point(valid.lower), step).lower
            val fHi = numericalLogBox(RealBox.point(valid.upper), step).lower
            addFiniteCut(cuts, concaveSecantLower(valid.lower, valid.upper, fLo, fHi))
        }
        return cuts
    }

    private fun logBaseNumericalEstimators(
        box: RealBox,
        base: BigFraction,
        anchor: Double?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        val valid = box.intersect(RealBox.NONNEGATIVE)
        if (valid.isEmpty || valid.upper <= 0.0 || valid.lower <= 0.0) return emptyList()
        val lnBase = numericalLogBox(base.outwardRealBox(), step)
        if (!lnBase.isBounded || 0.0 in lnBase) return emptyList()
        val invLnBase = numericalReciprocalBox(lnBase)
        val eval: (Double) -> RealBox = { x -> numericalLogBaseBox(RealBox.point(x), base, step) }
        val deriv: (Double) -> RealBox = { x -> invLnBase.timesOutward(numericalReciprocalBox(RealBox.point(x))) }
        return if (base > BigFraction.ONE) concaveNumericalEstimators(valid, anchor, eval, deriv)
        else convexNumericalEstimators(valid, anchor, eval, deriv)
    }

    private fun tanNumericalEstimators(box: RealBox, anchor: Double?, step: () -> Unit): List<NumericalLinearCut> {
        if (!box.isBounded || box.isPoint) return emptyList()
        val img = circularBox(CircularFunction.TAN, box, step) ?: return emptyList()
        val derivRange = RealBox.ONE.plusOutward(img.squareOutward())
        val eval: (Double) -> RealBox = { x ->
            circularBox(CircularFunction.TAN, RealBox(x, x), step) ?: img
        }
        val deriv: (Double) -> RealBox = { x -> RealBox.ONE.plusOutward(eval(x).squareOutward()) }
        return when {
            img.lower >= 0.0 -> convexNumericalEstimators(box, anchor, eval, deriv)
            img.upper <= 0.0 -> concaveNumericalEstimators(box, anchor, eval, deriv)
            else -> mvtStripNumericalEstimators(box, anchor, derivRange, eval)
        }
    }

    private fun atan2NumericalEstimators(
        op: NonlinearOperator.Atan2,
        ord: RealBox,
        absBox: RealBox,
        anchor: DoubleArray?,
        step: () -> Unit,
    ): List<NumericalLinearCut> {
        if (!ord.isBounded || !absBox.isBounded) return emptyList()
        // Smooth away from the branch cut {y = 0, x <= 0}: require x > 0 or y > 0 or y < 0.
        val smooth = absBox.lower > 0.0 || ord.lower > 0.0 || ord.upper < 0.0
        if (!smooth) return emptyList()
        val rSq = ord.squareOutward().plusOutward(absBox.squareOutward())
        if (rSq.lower <= 0.0) return emptyList()
        val ya = anchor?.getOrNull(0)?.takeIf { it.isFinite() && it in ord } ?: (0.5 * ord.lower + 0.5 * ord.upper)
        val xa =
            anchor?.getOrNull(1)?.takeIf { it.isFinite() && it in absBox } ?: (0.5 * absBox.lower + 0.5 * absBox.upper)
        val fAt = RealBox.fromFloatInterval(
            atan2Image(ya, ya, xa, xa, op.negativeZeroOrdinate, op.negativeZeroAbscissa,
                op.ordinateIncludesZero, op.abscissaIncludesZero, step),
        )
        val dyBox = numericalQuotientBox(absBox, rSq)
        val dxBox = numericalQuotientBox(ord.negate(), rSq)
        return bivariateMvtEstimators(ord, absBox, ya, xa, fAt, dyBox, dxBox)
    }

    private fun bivariateMvtEstimators(
        x0Box: RealBox,
        x1Box: RealBox,
        a0: Double,
        a1: Double,
        fAt: RealBox,
        g0Box: RealBox,
        g1Box: RealBox,
    ): List<NumericalLinearCut> {
        if (!fAt.isBounded || !g0Box.isBounded || !g1Box.isBounded) return emptyList()
        val m0 = 0.5 * g0Box.lower + 0.5 * g0Box.upper
        val m1 = 0.5 * g1Box.lower + 0.5 * g1Box.upper
        if (!m0.isFinite() || !m1.isFinite()) return emptyList()
        val e0 = maxOf(abs(g0Box.lower - m0), abs(g0Box.upper - m0)).nextUp()
        val e1 = maxOf(abs(g1Box.lower - m1), abs(g1Box.upper - m1)).nextUp()
        val d0 = maxOf((a0 - x0Box.lower).nextUp(), (x0Box.upper - a0).nextUp()).coerceAtLeast(0.0)
        val d1 = maxOf((a1 - x1Box.lower).nextUp(), (x1Box.upper - a1).nextUp()).coerceAtLeast(0.0)
        val err = outwardAddUpper(productUpper(e0, d0), productUpper(e1, d1))
        if (!err.isFinite()) return emptyList()
        val linLo = outwardAddLower(productLower(m0, a0), productLower(m1, a1))
        val linHi = outwardAddUpper(productUpper(m0, a0), productUpper(m1, a1))
        val loInt = ((fAt.lower - linHi).nextDown() - err).nextDown()
        val hiInt = ((fAt.upper - linLo).nextUp() + err).nextUp()
        val cuts = ArrayList<NumericalLinearCut>(2)
        if (loInt.isFinite()) {
            // y >= m0*x0 + m1*x1 + loInt  <=>  m0*x0 + m1*x1 - y <= -loInt
            addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0, 1), doubleArrayOf(m0, m1), -1.0, -loInt))
        }
        if (hiInt.isFinite()) {
            // y <= m0*x0 + m1*x1 + hiInt  <=>  -m0*x0 - m1*x1 + y <= hiInt
            addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0, 1), doubleArrayOf(-m0, -m1), 1.0, hiInt))
        }
        return cuts
    }

    private fun backwardIntPowerExact(
        arg: ExactBox,
        exponent: Int,
        image: ExactBox,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): ExactBox {
        if (exponent == 0) return if (BigFraction.ONE in image) arg else ExactBox.EMPTY
        if (exponent == 1) return arg.intersect(image)
        if (exponent < 0) {
            if (image.isPoint && image.lower == BigFraction.ZERO) return ExactBox.EMPTY
            val invImg = arithmetic.exactReciprocalBox(image)
            return if (exponent ==
                Int.MIN_VALUE) arg else backwardIntPowerExact(arg, -exponent, invImg, arithmetic, terms)
        }
        val even = (exponent and 1) == 0
        return if (even) {
            val y = image.intersect(ExactBox.NONNEGATIVE)
            if (y.isEmpty) return ExactBox.EMPTY
            val rHi = y.upper?.let { arithmetic.exactPositiveNthRootPoint(it, exponent, terms).upper }
            val rLo = y.lower?.takeIf { it.signum() > 0 }
                ?.let { arithmetic.exactPositiveNthRootPoint(it, exponent, terms).lower }
            intersectExactSymmetricMagnitude(arg, rLo, rHi)
        } else {
            val lo = image.lower?.let { v ->
                if (v.signum() >= 0) arithmetic.exactPositiveNthRootPoint(v, exponent, terms).lower
                else arithmetic.exactPositiveNthRootPoint(v.negated(), exponent, terms).upper.negated()
            }
            val hi = image.upper?.let { v ->
                if (v.signum() >= 0) arithmetic.exactPositiveNthRootPoint(v, exponent, terms).upper
                else arithmetic.exactPositiveNthRootPoint(v.negated(), exponent, terms).lower.negated()
            }
            arg.intersect(ExactBox(lo, hi))
        }
    }

    private fun backwardRationalPowerExact(
        arg: ExactBox,
        exponent: BigFraction,
        image: ExactBox,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): ExactBox {
        if (exponent.isZero) return if (BigFraction.ONE in image) arg else ExactBox.EMPTY
        exponent.toIntExactOrNull()?.let { return backwardIntPowerExact(arg, it, image, arithmetic, terms) }
        val y = image.intersect(ExactBox.NONNEGATIVE)
        if (y.isEmpty) return ExactBox.EMPTY
        val base = arg.intersect(ExactBox.NONNEGATIVE)
        if (base.isEmpty ||
            (exponent.signum() < 0 && base.upper != null && base.upper.signum() <= 0)) return ExactBox.EMPTY
        return base.intersect(arithmetic.exactRationalPowerBox(y, exponent.reciprocal(), terms))
    }

    private fun backwardVariablePowerExact(
        base: ExactBox,
        exp: ExactBox,
        image: ExactBox,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): List<ExactBox> {
        var newBase = base
        var newExp = exp
        val posImg = image.intersect(ExactBox.NONNEGATIVE)
        if (newBase.lower != null && newBase.lower.signum() > 0 && !posImg.isEmpty &&
            (posImg.upper == null || posImg.upper.signum() > 0)
        ) {
            val lnY = arithmetic.exactLogBox(posImg, terms)
            val lnX = arithmetic.exactLogBox(newBase, terms)
            if (lnX.hasStrictSign) {
                newExp = newExp.intersect(arithmetic.exactQuotientBox(lnY, lnX))
            }
            if (newExp.hasStrictSign) {
                newBase = newBase.intersect(arithmetic.exactExpBox(arithmetic.exactQuotientBox(lnY, newExp), terms))
            }
        }
        return listOf(newBase, newExp)
    }

    private inline fun addExactRelaxationCuts(
        out: MutableList<ExactLinearCut>,
        box: ExactBox,
        anchor: BigFraction?,
        arithmetic: TranscendentalArithmetic,
        roundCoefficients: Boolean,
        relax: (RationalEnclosure, BigFraction) -> com.eignex.klause.arithmetic.transcendental.TranscendentalRelaxation,
    ) {
        val domain = box.toEnclosure() ?: return
        if (domain.isPoint) return
        val at = arithmetic.anchorOrMidpoint(domain, anchor)
        val rel = relax(domain, at)
        exactRelaxationCut(domain, rel.lowerSlope, rel.lowerIntercept, false, roundCoefficients, arithmetic)
            ?.let(out::add)
        exactRelaxationCut(domain, rel.upperSlope, rel.upperIntercept, true, roundCoefficients, arithmetic)
            ?.let(out::add)
    }

    private fun addUnboundedExpTangent(
        out: MutableList<ExactLinearCut>,
        anchor: BigFraction,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ) {
        val rounded = arithmetic.roundOutward(anchor, upper = false)
        val rawSlope = arithmetic.exp(RationalEnclosure.point(rounded), terms).lower
        val slope = arithmetic.roundOutward(rawSlope, upper = true)
        if (slope.signum() <= 0 || !slope.fitsExactLp()) return
        val atSlope = arithmetic.log(RationalEnclosure.point(slope), terms)
        val rawIntercept = arithmetic.multiply(slope, arithmetic.add(BigFraction.ONE, atSlope.upper.negated()))
        val intercept = arithmetic.roundOutward(rawIntercept, upper = false)
        if (intercept.fitsExactLp()) {
            out += ExactLinearCut(intArrayOf(0), listOf(slope), BigFraction.MINUS_ONE, intercept.negated())
        }
    }

    private fun addUnboundedLogTangent(
        out: MutableList<ExactLinearCut>,
        anchor: BigFraction,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ) {
        val rounded = arithmetic.roundOutward(anchor, upper = true)
        if (rounded.signum() <= 0) return
        val slope = arithmetic.divide(BigFraction.ONE, rounded)
        val ymax = arithmetic.log(RationalEnclosure.point(rounded), terms).upper
        val intercept = arithmetic.roundOutward(arithmetic.add(ymax, BigFraction.MINUS_ONE), upper = true)
        if (slope.fitsExactLp() && intercept.fitsExactLp()) {
            out += ExactLinearCut(intArrayOf(0), listOf(slope.negated()), BigFraction.ONE, intercept)
        }
    }

    private fun exactRelaxationCut(
        domain: RationalEnclosure,
        slope: BigFraction,
        intercept: BigFraction,
        upper: Boolean,
        roundCoefficients: Boolean,
        arithmetic: TranscendentalArithmetic,
    ): ExactLinearCut? = if (roundCoefficients) {
        arithmetic.exactBoundedLine(domain, slope, intercept, upper)
    } else {
        ExactLinearCut(
            intArrayOf(0),
            listOf(if (upper) slope.negated() else slope),
            if (upper) BigFraction.ONE else BigFraction.MINUS_ONE,
            if (upper) intercept else intercept.negated(),
        )
    }

    private fun exactIntPowerEstimators(
        box: ExactBox,
        exponent: Int,
        anchor: BigFraction?,
        arithmetic: TranscendentalArithmetic,
    ): List<ExactLinearCut> {
        if (box.isEmpty || box.isPoint) return emptyList()
        if (exponent == 0) {
            return resultIsOneExact()
        }
        if (exponent == 1) {
            return listOf(
                ExactLinearCut(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.ZERO),
                ExactLinearCut(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ONE, BigFraction.ZERO),
            )
        }
        val eval: (BigFraction) -> RationalEnclosure = { x ->
            checkNotNull(arithmetic.exactIntPowerBox(ExactBox.point(x), exponent).toEnclosure())
        }
        val deriv: (BigFraction) -> RationalEnclosure = { x ->
            val p = if (exponent == Int.MIN_VALUE) {
                val powMin = checkNotNull(arithmetic.exactIntPowerBox(ExactBox.point(x), Int.MIN_VALUE).toEnclosure())
                arithmetic.multiply(powMin, RationalEnclosure.point(arithmetic.divide(BigFraction.ONE, x)))
            } else {
                checkNotNull(arithmetic.exactIntPowerBox(ExactBox.point(x), exponent - 1).toEnclosure())
            }
            arithmetic.multiply(RationalEnclosure.point(BigFraction.ofLong(exponent.toLong())), p)
        }
        return when {
            exponent > 0 && (exponent and 1) == 0 -> arithmetic.exactConvexEstimators(box, anchor, eval, deriv)
            exponent > 0 -> arithmetic.exactSCurveEstimators(box, anchor, convexBelowZero = false, eval, deriv)
            box.lower != null && box.lower.signum() > 0 -> arithmetic.exactConvexEstimators(box, anchor, eval, deriv)
            box.upper != null && box.upper.signum() < 0 ->
                if ((exponent and 1) == 0) arithmetic.exactConvexEstimators(box, anchor, eval, deriv)
                else arithmetic.exactConcaveEstimators(box, anchor, eval, deriv)
            else -> emptyList()
        }
    }

    private fun exactRationalPowerEstimators(
        box: ExactBox,
        exponent: BigFraction,
        anchor: BigFraction?,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): List<ExactLinearCut> {
        if (exponent.isInteger) {
            exponent.toIntExactOrNull()?.let { return exactIntPowerEstimators(box, it, anchor, arithmetic) }
            if (box.lower == null || box.lower.signum() < 0) return emptyList()
        }
        val valid = box.intersect(ExactBox.NONNEGATIVE)
        val enc = valid.toEnclosure() ?: return emptyList()
        if (enc.isPoint || enc.lower.signum() <= 0) return emptyList()
        val eval: (BigFraction) -> RationalEnclosure = { x ->
            checkNotNull(arithmetic.exactRationalPowerBox(ExactBox.point(x), exponent, terms).toEnclosure())
        }
        val deriv: (BigFraction) -> RationalEnclosure = { x ->
            val p = checkNotNull(
                arithmetic.exactRationalPowerBox(ExactBox.point(x), exponent - BigFraction.ONE, terms).toEnclosure(),
            )
            arithmetic.multiply(RationalEnclosure.point(exponent), p)
        }
        return when {
            exponent > BigFraction.ONE || exponent.signum() < 0 ->
                arithmetic.exactConvexEstimators(valid, anchor, eval, deriv)
            else -> arithmetic.exactConcaveEstimators(valid, anchor, eval, deriv)
        }
    }

    private fun exactSignedPowerEstimators(
        box: ExactBox,
        exponent: BigFraction,
        anchor: BigFraction?,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): List<ExactLinearCut> {
        val enc = box.toEnclosure() ?: return emptyList()
        if (enc.isPoint) return emptyList()
        if (exponent < BigFraction.ONE && enc.contains(BigFraction.ZERO)) return emptyList()
        val eval: (BigFraction) -> RationalEnclosure = { x ->
            checkNotNull(arithmetic.exactSignedPowerBox(ExactBox.point(x), exponent, terms).toEnclosure())
        }
        val deriv: (BigFraction) -> RationalEnclosure = { x ->
            val a = if (x.signum() < 0) x.negated() else x
            if (a.isZero) RationalEnclosure.point(if (exponent ==
                BigFraction.ONE) BigFraction.ONE else BigFraction.ZERO)
            else {
                val p = checkNotNull(
                    arithmetic.exactRationalPowerBox(
                        ExactBox.point(a),
                        exponent - BigFraction.ONE,
                        terms,
                    ).toEnclosure(),
                )
                arithmetic.multiply(RationalEnclosure.point(exponent), p)
            }
        }
        return arithmetic.exactSCurveEstimators(box, anchor, convexBelowZero = exponent < BigFraction.ONE, eval, deriv)
    }

    private fun exactVariablePowerEstimators(
        base: ExactBox,
        exp: ExactBox,
        anchor: List<BigFraction>?,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): List<ExactLinearCut> {
        if (exp.isPoint) {
            return exactRationalPowerEstimators(base, checkNotNull(exp.lower), anchor?.getOrNull(0), arithmetic, terms)
        }
        if (base.isPoint && base.lower != null && base.lower.signum() > 0) {
            return estimatorsExact(NonlinearOperator.ExpBase(base.lower), listOf(exp), ExactBox.ENTIRE,
                anchor?.getOrNull(1)?.let(::listOf), arithmetic, terms).map { cut ->
                ExactLinearCut(IntArray(cut.argIndices.size) { 1 }, cut.argCoeffs, cut.resultCoeff, cut.rhs, cut.strict)
            }
        }
        val bEnc = base.toEnclosure() ?: return emptyList()
        val eEnc = exp.toEnclosure() ?: return emptyList()
        if (bEnc.lower.signum() <= 0) return emptyList()
        val xa = arithmetic.anchorOrMidpoint(bEnc, anchor?.getOrNull(0))
        val za = arithmetic.anchorOrMidpoint(eEnc, anchor?.getOrNull(1))
        val fAt = arithmetic.exactVariablePowerBox(ExactBox.point(xa), ExactBox.point(za), terms).toEnclosure()
            ?: return emptyList()
        val fBox = arithmetic.exactVariablePowerBox(base, exp, terms).toEnclosure() ?: return emptyList()
        val lnX = arithmetic.log(bEnc, terms)
        val dfDx = arithmetic.multiply(arithmetic.multiply(eEnc, fBox), arithmetic.reciprocal(bEnc))
        val dfDz = arithmetic.multiply(fBox, lnX)
        return exactBivariateMvtEstimators(bEnc, eEnc, xa, za, fAt, dfDx, dfDz, arithmetic)
    }

    private fun exactAtan2Estimators(
        ord: ExactBox,
        absBox: ExactBox,
        anchor: List<BigFraction>?,
        arithmetic: TranscendentalArithmetic,
        terms: Int,
    ): List<ExactLinearCut> {
        val oEnc = ord.toEnclosure() ?: return emptyList()
        val aEnc = absBox.toEnclosure() ?: return emptyList()
        val smooth = aEnc.lower.signum() > 0 || oEnc.lower.signum() > 0 || oEnc.upper.signum() < 0
        if (!smooth) return emptyList()
        val rSq =
            arithmetic.exactBoxAdd(arithmetic.exactBoxSquare(ord), arithmetic.exactBoxSquare(absBox)).toEnclosure()
                ?: return emptyList()
        if (rSq.lower.signum() <= 0) return emptyList()
        val ya = arithmetic.anchorOrMidpoint(oEnc, anchor?.getOrNull(0))
        val xa = arithmetic.anchorOrMidpoint(aEnc, anchor?.getOrNull(1))
        val fAt =
            arithmetic.exactAtan2Box(ExactBox.point(ya), ExactBox.point(xa), terms).toEnclosure() ?: return emptyList()
        val invR = arithmetic.reciprocal(rSq)
        val dyBox = arithmetic.multiply(aEnc, invR)
        val dxBox = arithmetic.multiply(arithmetic.negate(oEnc), invR)
        return exactBivariateMvtEstimators(oEnc, aEnc, ya, xa, fAt, dyBox, dxBox, arithmetic)
    }

    private fun exactBivariateMvtEstimators(
        x0Enc: RationalEnclosure,
        x1Enc: RationalEnclosure,
        a0: BigFraction,
        a1: BigFraction,
        fAt: RationalEnclosure,
        g0Enc: RationalEnclosure,
        g1Enc: RationalEnclosure,
        arithmetic: TranscendentalArithmetic,
    ): List<ExactLinearCut> {
        val two = BigFraction.ofLong(2L)
        val g0Mid = arithmetic.divide(arithmetic.add(g0Enc.lower, g0Enc.upper), two)
        val g1Mid = arithmetic.divide(arithmetic.add(g1Enc.lower, g1Enc.upper), two)
        val m0 = arithmetic.roundOutward(g0Mid, upper = false)
        val m1 = arithmetic.roundOutward(g1Mid, upper = false)
        if (!m0.fitsExactLp() || !m1.fitsExactLp()) return emptyList()
        val e0 = arithmetic.farthestDistance(g0Enc, m0)
        val e1 = arithmetic.farthestDistance(g1Enc, m1)
        val d0 = arithmetic.farthestDistance(x0Enc, a0)
        val d1 = arithmetic.farthestDistance(x1Enc, a1)
        val err = arithmetic.add(arithmetic.multiply(e0, d0), arithmetic.multiply(e1, d1))
        val lin = arithmetic.add(arithmetic.multiply(m0, a0), arithmetic.multiply(m1, a1))
        val loBase = arithmetic.add(arithmetic.add(fAt.lower, lin.negated()), err.negated())
        val hiBase = arithmetic.add(arithmetic.add(fAt.upper, lin.negated()), err)
        val loInt = arithmetic.roundOutward(loBase, upper = false)
        val hiInt = arithmetic.roundOutward(hiBase, upper = true)
        val cuts = ArrayList<ExactLinearCut>(2)
        if (loInt.fitsExactLp()) {
            cuts += ExactLinearCut(intArrayOf(0, 1), listOf(m0, m1), BigFraction.MINUS_ONE, loInt.negated())
        }
        if (hiInt.fitsExactLp()) {
            cuts += ExactLinearCut(intArrayOf(0, 1), listOf(m0.negated(), m1.negated()), BigFraction.ONE, hiInt)
        }
        return cuts
    }

    /**
     * Exact floating-point partial derivatives `df / d(args[k])` evaluated at [args] (with precomputed
     * function value [value]), or `null` at non-differentiable points or for operators where the caller
     * should fall back to central finite differences.
     */
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    fun analyticGradientNumerical(op: NonlinearOperator, args: DoubleArray, value: Double): DoubleArray? {
        if (args.size != op.arity || !value.isFinite()) return null
        val grad: DoubleArray = when (op) {
            NonlinearOperator.Square -> doubleArrayOf(2.0 * args[0])
            NonlinearOperator.Product -> doubleArrayOf(args[1], args[0])
            NonlinearOperator.Reciprocal -> {
                val x = args[0]
                if (x == 0.0) return null
                doubleArrayOf((-1.0 / x) / x)
            }
            NonlinearOperator.Quotient -> {
                val v = args[1]
                if (v == 0.0) return null
                doubleArrayOf(1.0 / v, -value / v)
            }
            is NonlinearOperator.IntPower -> {
                val x = args[0]
                val k = op.exponent
                val slope = when {
                    k == 0 -> 0.0
                    k == 1 -> 1.0
                    k == 2 -> 2.0 * x
                    x == 0.0 -> if (k > 1) 0.0 else return null
                    else -> k.toDouble() * x.pow(k - 1)
                }
                doubleArrayOf(slope)
            }
            NonlinearOperator.Sqrt -> {
                if (args[0] <= 0.0 || value <= 0.0) return null
                doubleArrayOf(0.5 / value)
            }
            NonlinearOperator.Exp -> doubleArrayOf(value)
            is NonlinearOperator.ExpBase -> {
                val b = op.base.toDouble()
                if (!(b > 0.0) || !b.isFinite()) return null
                doubleArrayOf(value * ln(b))
            }
            NonlinearOperator.Log -> {
                if (args[0] <= 0.0) return null
                doubleArrayOf(1.0 / args[0])
            }
            is NonlinearOperator.LogBase -> {
                val b = op.base.toDouble()
                if (args[0] <= 0.0 || !(b > 0.0) || b == 1.0 || !b.isFinite()) return null
                doubleArrayOf((1.0 / args[0]) / ln(b))
            }
            NonlinearOperator.Logistic -> doubleArrayOf(value * (1.0 - value))
            NonlinearOperator.Sin -> doubleArrayOf(cos(args[0]))
            NonlinearOperator.Cos -> doubleArrayOf(-sin(args[0]))
            NonlinearOperator.Tan -> {
                val c = cos(args[0])
                if (c == 0.0) return null
                doubleArrayOf(1.0 / (c * c))
            }
            NonlinearOperator.Asin -> {
                val d = 1.0 - args[0] * args[0]
                if (d <= 0.0) return null
                doubleArrayOf(1.0 / sqrt(d))
            }
            NonlinearOperator.Acos -> {
                val d = 1.0 - args[0] * args[0]
                if (d <= 0.0) return null
                doubleArrayOf(-1.0 / sqrt(d))
            }
            NonlinearOperator.Atan -> {
                val inv = 1.0 / hypot(1.0, args[0])
                doubleArrayOf(inv * inv)
            }
            is NonlinearOperator.Atan2 -> {
                val y = args[0]
                val x = args[1]
                val scale = maxOf(abs(x), abs(y))
                if (scale <= 0.0 || !scale.isFinite()) return null
                val xs = x / scale
                val ys = y / scale
                val denom = xs * xs + ys * ys
                doubleArrayOf((xs / denom) / scale, (-ys / denom) / scale)
            }
            NonlinearOperator.Sinh -> doubleArrayOf(cosh(args[0]))
            NonlinearOperator.Cosh -> doubleArrayOf(sinh(args[0]))
            NonlinearOperator.Tanh -> doubleArrayOf(1.0 - value * value)
            NonlinearOperator.Asinh -> doubleArrayOf(1.0 / hypot(1.0, args[0]))
            NonlinearOperator.Acosh -> {
                val x = args[0]
                if (x <= 1.0) return null
                val root = sqrt(x - 1.0)
                val other = sqrt(x + 1.0)
                if (root <= 0.0 || other <= 0.0) return null
                doubleArrayOf((1.0 / root) / other)
            }
            NonlinearOperator.Atanh -> {
                val d = 1.0 - args[0] * args[0]
                if (d <= 0.0) return null
                doubleArrayOf(1.0 / d)
            }
            is NonlinearOperator.EuclideanNorm -> {
                if (value <= 0.0) return null
                DoubleArray(args.size) { args[it] / value }
            }
            NonlinearOperator.Abs -> when {
                args[0] > 0.0 -> doubleArrayOf(1.0)
                args[0] < 0.0 -> doubleArrayOf(-1.0)
                else -> return null
            }
            else -> return null
        }
        return if (grad.all { it.isFinite() }) grad else null
    }
}
