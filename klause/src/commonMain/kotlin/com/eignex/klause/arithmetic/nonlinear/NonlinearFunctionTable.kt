package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.CircularFunction
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.cosh
import kotlin.math.hypot
import kotlin.math.ln
import kotlin.math.pow
import kotlin.math.sin
import kotlin.math.sinh
import kotlin.math.sqrt

/**
 * Single operator table for spatial branch-and-bound.
 *
 * Every [NonlinearOperator] has one forward interval evaluation, one backward bound propagation and one set of linear
 * under- and over-estimators. They run over a [BoxArithmetic]: outward binary64 for the numerical entries, and
 * certified rational enclosures for the exact ones.
 */
internal object NonlinearFunctionTable {

    fun forwardNumerical(op: NonlinearOperator, args: List<RealBox>, step: () -> Unit = {}): RealBox =
        NumericalBoxArithmetic(step).forward(op, args)

    // Null signals an empty operand.
    fun backwardNumerical(
        op: NonlinearOperator,
        args: List<RealBox>,
        image: RealBox,
        step: () -> Unit = {},
    ): List<RealBox>? = NumericalBoxArithmetic(step).backward(op, args, image)

    fun estimatorsNumerical(
        op: NonlinearOperator,
        args: List<RealBox>,
        image: RealBox,
        anchor: DoubleArray? = null,
        step: () -> Unit = {},
    ): List<NumericalLinearCut> = NumericalBoxArithmetic(step).estimators(op, args, image, anchor?.asList())

    fun forwardExact(
        op: NonlinearOperator,
        args: List<ExactBox>,
        arithmetic: TranscendentalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): ExactBox = ExactBoxArithmetic(arithmetic, terms).forward(op, args)

    // Null signals an empty operand.
    fun backwardExact(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
        arithmetic: TranscendentalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): List<ExactBox>? = ExactBoxArithmetic(arithmetic, terms).backward(op, args, image)

    fun estimatorsExact(
        op: NonlinearOperator,
        args: List<ExactBox>,
        image: ExactBox,
        anchor: List<BigFraction>? = null,
        arithmetic: TranscendentalArithmetic,
        terms: Int = DEFAULT_EXACT_TERMS,
    ): List<ExactLinearCut> = ExactBoxArithmetic(arithmetic, terms).estimators(op, args, image, anchor)

    @Suppress("CyclomaticComplexMethod")
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.forward(
        op: NonlinearOperator,
        args: List<B>,
    ): B {
        require(args.size == op.arity)
        if (args.any { it.isEmpty }) return empty
        step()
        val x = args[0]
        return when (op) {
            NonlinearOperator.Square -> square(x)
            NonlinearOperator.Product -> multiply(x, args[1])
            NonlinearOperator.Reciprocal -> reciprocal(x)
            NonlinearOperator.Quotient -> quotient(x, args[1])
            is NonlinearOperator.IntPower -> intPower(x, op.exponent)
            NonlinearOperator.Sqrt -> sqrt(x)
            is NonlinearOperator.RationalPower -> rationalPower(x, op.exponent)
            is NonlinearOperator.SignedPower -> signedPower(x, op.exponent)
            NonlinearOperator.VariablePower -> variablePower(x, args[1])
            NonlinearOperator.Exp -> exp(x)
            is NonlinearOperator.ExpBase -> expBase(x, op.base)
            NonlinearOperator.Log -> log(x)
            is NonlinearOperator.LogBase -> logBase(x, op.base)
            NonlinearOperator.Logistic -> logistic(x)
            NonlinearOperator.Sin -> circular(CircularFunction.SIN, x)
            NonlinearOperator.Cos -> circular(CircularFunction.COS, x)
            NonlinearOperator.Tan -> circular(CircularFunction.TAN, x)
            NonlinearOperator.Asin -> circular(CircularFunction.ASIN, x.intersect(unit))
            NonlinearOperator.Acos -> circular(CircularFunction.ACOS, x.intersect(unit))
            NonlinearOperator.Atan -> circular(CircularFunction.ATAN, x)
            is NonlinearOperator.Atan2 -> atan2(op, x, args[1])
            NonlinearOperator.Sinh -> sinh(x)
            NonlinearOperator.Cosh -> cosh(x)
            NonlinearOperator.Tanh -> tanh(x)
            NonlinearOperator.Asinh -> asinh(x)
            NonlinearOperator.Acosh -> acosh(x)
            NonlinearOperator.Atanh -> atanh(x)
            is NonlinearOperator.EuclideanNorm -> sqrt(args.fold(zero) { sum, arg -> add(sum, square(arg)) })
            NonlinearOperator.Abs -> x.magnitude()
            is NonlinearOperator.Minimum -> args.reduce { a, b -> a.minWith(b) }
            is NonlinearOperator.Maximum -> args.reduce { a, b -> a.maxWith(b) }
        }
    }

    // An operand that cannot reach the image comes back empty, and the caller of this table then sees null.
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.backward(
        op: NonlinearOperator,
        args: List<B>,
        image: B,
    ): List<B>? {
        require(args.size == op.arity)
        if (image.isEmpty || args.any { it.isEmpty }) return null
        step()
        val updated = if (op is NonlinearOperator.Unary) {
            listOf(args[0].intersect(preimage(op, args[0], image)))
        } else {
            backwardOperands(op, args, image)
        }
        return updated?.takeUnless { operands -> operands.any { it.isEmpty } }
    }

    @Suppress("CyclomaticComplexMethod")
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.preimage(
        op: NonlinearOperator.Unary,
        arg: B,
        image: B,
    ): B = when (op) {
        NonlinearOperator.Square -> withMagnitude(arg, sqrt(image))
        NonlinearOperator.Reciprocal -> reciprocal(image)
        is NonlinearOperator.IntPower -> intPowerPreimage(arg, op.exponent, image)
        NonlinearOperator.Sqrt -> square(image.intersect(nonnegative)).intersect(nonnegative)
        is NonlinearOperator.RationalPower -> rationalPowerPreimage(arg, op.exponent, image)
        is NonlinearOperator.SignedPower -> signedPower(image, op.exponent.reciprocal())
        NonlinearOperator.Exp -> log(image)
        is NonlinearOperator.ExpBase ->
            if (op.base != BigFraction.ONE) logBase(image, op.base)
            else if (one.intersect(image).isEmpty) empty else arg
        NonlinearOperator.Log -> positivePart(arg, exp(image))
        is NonlinearOperator.LogBase -> positivePart(arg, expBase(image, op.base))
        NonlinearOperator.Logistic -> logisticInverse(image)
        NonlinearOperator.Sin -> periodicPreimage(CircularFunction.SIN, arg, image)
        NonlinearOperator.Cos -> periodicPreimage(CircularFunction.COS, arg, image)
        NonlinearOperator.Tan -> periodicPreimage(CircularFunction.TAN, arg, image)
        NonlinearOperator.Asin ->
            circular(CircularFunction.SIN, image.intersect(halfPi.hull(halfPi.negate()))).intersect(unit)
        NonlinearOperator.Acos -> circular(CircularFunction.COS, image.intersect(zero.hull(pi))).intersect(unit)
        NonlinearOperator.Atan -> when {
            image.isBelow(halfPi.negate()) || halfPi.isBelow(image) -> empty
            halfPi.negate().isBelow(image) && image.isBelow(halfPi) -> circular(CircularFunction.TAN, image)
            else -> arg
        }
        NonlinearOperator.Sinh -> asinh(image)
        NonlinearOperator.Cosh -> withMagnitude(arg, acosh(image))
        NonlinearOperator.Tanh -> atanh(image)
        NonlinearOperator.Asinh -> sinh(image)
        NonlinearOperator.Acosh -> cosh(image.intersect(nonnegative)).intersect(one.openAbove())
        NonlinearOperator.Atanh -> tanh(image).let {
            val inside = arg.intersect(it)
            if (inside == one || inside == one.negate()) empty else it
        }
        NonlinearOperator.Abs -> withMagnitude(arg, image.intersect(nonnegative))
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.backwardOperands(
        op: NonlinearOperator,
        args: List<B>,
        image: B,
    ): List<B>? = when (op) {
        NonlinearOperator.Product -> {
            val left = productOperand(args[0], args[1], image)
            listOf(left, productOperand(args[1], left, image))
        }
        // y = u / v  <=>  u = y * v, v != 0
        NonlinearOperator.Quotient -> {
            val numerator = args[0].intersect(multiply(image, args[1]))
            val denominator = if (image.isPositive || image.isNegative) {
                args[1].intersect(quotient(numerator, image))
            } else args[1]
            if (denominator.isZero) null else listOf(numerator, denominator)
        }
        NonlinearOperator.VariablePower -> backwardVariablePower(args[0], args[1], image)
        is NonlinearOperator.Atan2 -> backwardAtan2(args[0], args[1], image)
        is NonlinearOperator.EuclideanNorm -> backwardNorm(args, image)
        is NonlinearOperator.Minimum -> extremumOperands(args, image.openAbove(), image.openBelow())
        is NonlinearOperator.Maximum -> extremumOperands(args, image.openBelow(), image.openAbove())
        is NonlinearOperator.Unary -> error("unary operators have a preimage")
    }

    // Every operand of an extremum stays on the image's side of it, and one attains the image. The last operand that
    // still can therefore carries the image's far bound.
    private fun <B : OperandBox<B>> extremumOperands(args: List<B>, side: B, attained: B): List<B>? {
        val operands = args.mapTo(ArrayList(args.size)) { it.intersect(side) }
        val eligible = operands.indices.filter { !operands[it].intersect(attained).isEmpty }
        if (eligible.size == 1) operands[eligible[0]] = operands[eligible[0]].intersect(attained)
        return operands.takeIf { eligible.isNotEmpty() }
    }

    private fun <B : OperandBox<B>> withMagnitude(box: B, magnitude: B): B =
        box.intersect(magnitude).hull(box.intersect(magnitude.negate()))

    // The part of a logarithm's argument in `preimage`, empty when no positive value is left.
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.positivePart(arg: B, preimage: B): B =
        preimage.intersect(nonnegative).let { if (arg.intersect(it).isNonpositive) empty else it }

    // A zero factor leaves the other one free when the product can be zero.
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.productOperand(
        target: B,
        other: B,
        image: B,
    ): B = if (other.containsZero && image.containsZero) target else target.intersect(quotient(image, other))

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.intPowerPreimage(
        arg: B,
        exponent: Int,
        image: B,
    ): B = when {
        exponent == 0 -> if (one.intersect(image).isEmpty) empty else arg
        exponent == 1 -> image
        exponent == Int.MIN_VALUE -> if (image.isZero) empty else arg
        exponent < 0 -> reciprocal(image).let { if (it.isEmpty) empty else intPowerPreimage(arg, -exponent, it) }
        (exponent and 1) == 0 -> withMagnitude(arg, root(image.intersect(nonnegative), exponent))
        else -> root(image.intersect(nonnegative), exponent)
            .hull(root(image.negate().intersect(nonnegative), exponent).negate())
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.rationalPowerPreimage(
        arg: B,
        exponent: BigFraction,
        image: B,
    ): B {
        exponent.toIntExactOrNull()?.let { return intPowerPreimage(arg, it, image) }
        val base = arg.intersect(nonnegative)
        if (exponent.signum() < 0 && base.isNonpositive) return empty
        return rationalPower(image.intersect(nonnegative), exponent.reciprocal()).intersect(nonnegative)
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.backwardVariablePower(
        base: B,
        exponent: B,
        image: B,
    ): List<B> {
        val logImage = log(image)
        if (!base.isPositive || logImage.isEmpty) return listOf(base, exponent)
        val logBase = log(base)
        val newExponent = if (logBase.containsZero) exponent else exponent.intersect(quotient(logImage, logBase))
        val newBase = if (newExponent.containsZero) base else base.intersect(exp(quotient(logImage, newExponent)))
        return listOf(newBase, newExponent)
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.backwardAtan2(
        ordinate: B,
        abscissa: B,
        image: B,
    ): List<B>? {
        val angle = image.intersect(pi.hull(pi.negate()))
        if (angle.isEmpty) return null
        var y = ordinate
        var x = abscissa
        if (angle.isPositive && angle.isBelow(pi)) y = y.intersect(nonnegative)
        if (angle.isNegative && pi.negate().isBelow(angle)) y = y.intersect(zero.openBelow())
        if (halfPi.negate().isBelow(angle) && angle.isBelow(halfPi)) {
            x = x.intersect(nonnegative)
            val tangent = if (x.isPositive) circular(CircularFunction.TAN, angle) else entire
            if (tangent.isBounded) {
                y = y.intersect(multiply(x, tangent))
                if (!tangent.containsZero) x = x.intersect(quotient(y, tangent))
            }
        }
        if (halfPi.isBelow(angle) || angle.isBelow(halfPi.negate())) x = x.intersect(zero.openBelow())
        return listOf(y, x)
    }

    // Prefix and suffix sums compute every excluded-coordinate sum in linear time without Inf - Inf cancellation.
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.backwardNorm(
        args: List<B>,
        image: B,
    ): List<B>? {
        val target = square(image.intersect(nonnegative))
        val squares = args.map {
            step()
            square(it)
        }
        val prefix = ArrayList<B>(args.size)
        var total = zero
        for (term in squares) {
            step()
            prefix += total
            total = add(total, term)
        }
        if (total.intersect(target).isEmpty) return null
        val out = ArrayList(args)
        var suffix = zero
        for (i in args.indices.reversed()) {
            step()
            out[i] = withMagnitude(args[i], sqrt(subtract(target, add(prefix[i], suffix))))
            suffix = add(suffix, squares[i])
        }
        return out
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod")
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.estimators(
        op: NonlinearOperator,
        args: List<B>,
        image: B,
        anchor: List<T>?,
    ): List<C> {
        require(args.size == op.arity)
        if (args.any { it.isEmpty } || image.isEmpty) return emptyList()
        step()
        val box = args[0]
        val at = anchor?.getOrNull(0)
        return when (op) {
            NonlinearOperator.Square -> squareCuts(box, at)
            NonlinearOperator.Product -> productCuts(box, args[1])
            NonlinearOperator.Reciprocal -> intPowerCuts(box, -1, at)
            NonlinearOperator.Quotient -> quotientCuts(box, args[1], image)
            is NonlinearOperator.IntPower -> intPowerCuts(box, op.exponent, at)
            NonlinearOperator.Sqrt -> concaveCuts(
                box.intersect(nonnegative), at,
                eval = this::sqrt,
                deriv = { reciprocal(multiply(sqrt(it), constant(BigFraction.ofLong(2L)))) },
            )
            is NonlinearOperator.RationalPower -> rationalPowerCuts(box, op.exponent, at)
            is NonlinearOperator.SignedPower -> sCurveCuts(
                box, at, convexBelowZero = op.exponent < BigFraction.ONE,
                eval = { signedPower(it, op.exponent) },
                deriv = {
                    multiply(constant(op.exponent), rationalPower(it.magnitude(), op.exponent - BigFraction.ONE))
                },
            )
            NonlinearOperator.VariablePower -> variablePowerCuts(box, args[1], anchor)
            NonlinearOperator.Exp -> expCuts(box, at)
            is NonlinearOperator.ExpBase -> expBaseCuts(box, op.base, at)
            NonlinearOperator.Log -> logCuts(box, at)
            is NonlinearOperator.LogBase -> {
                val scale = log(constant(op.base))
                val eval: (B) -> B = { quotient(log(it), scale) }
                val deriv: (B) -> B = { multiply(reciprocal(scale), reciprocal(it)) }
                when {
                    !box.isPositive -> emptyList()
                    op.base > BigFraction.ONE -> concaveCuts(box, at, eval, deriv)
                    else -> convexCuts(box, at, eval, deriv)
                }
            }
            NonlinearOperator.Logistic -> sCurveCuts(box, at, convexBelowZero = true, this::logistic) {
                val value = logistic(it)
                multiply(value, subtract(one, value))
            }
            NonlinearOperator.Sin -> waveCuts(CircularFunction.SIN, box, at)
            NonlinearOperator.Cos -> waveCuts(CircularFunction.COS, box, at)
            NonlinearOperator.Tan -> tanCuts(box, at)
            NonlinearOperator.Asin -> sCurveCuts(
                box.intersect(unit), at, convexBelowZero = false,
                eval = { circular(CircularFunction.ASIN, it) },
                deriv = { reciprocal(sqrt(subtract(one, square(it)))) },
            )
            NonlinearOperator.Acos -> sCurveCuts(
                box.intersect(unit), at, convexBelowZero = true,
                eval = { circular(CircularFunction.ACOS, it) },
                deriv = { reciprocal(sqrt(subtract(one, square(it)))).negate() },
            )
            NonlinearOperator.Atan -> atanCuts(box, at)
            is NonlinearOperator.Atan2 -> atan2Cuts(op, box, args[1], anchor)
            NonlinearOperator.Sinh -> sCurveCuts(box, at, convexBelowZero = false, this::sinh, this::cosh)
            NonlinearOperator.Cosh -> convexCuts(box, at, this::cosh, this::sinh)
            NonlinearOperator.Tanh ->
                sCurveCuts(box, at, convexBelowZero = true, this::tanh) { subtract(one, square(tanh(it))) }
            NonlinearOperator.Asinh ->
                sCurveCuts(box, at, convexBelowZero = true, this::asinh) { reciprocal(sqrt(add(one, square(it)))) }
            NonlinearOperator.Acosh -> concaveCuts(box.intersect(one.openAbove()), at, this::acosh) {
                reciprocal(sqrt(subtract(square(it), one)))
            }
            NonlinearOperator.Atanh -> sCurveCuts(box.intersect(unit), at, convexBelowZero = false, this::atanh) {
                reciprocal(subtract(one, square(it)))
            }
            is NonlinearOperator.EuclideanNorm -> normCuts(args, anchor)
            NonlinearOperator.Abs -> listOfNotNull(
                cut(intArrayOf(0), intArrayOf(1), -1, 0),
                cut(intArrayOf(0), intArrayOf(-1), -1, 0),
                secantAbove(box) { it.magnitude() },
            )
            // y <= x_i
            is NonlinearOperator.Minimum -> args.indices.map { cut(intArrayOf(it), intArrayOf(-1), 1, 0) }
            // y >= x_i
            is NonlinearOperator.Maximum -> args.indices.map { cut(intArrayOf(it), intArrayOf(1), -1, 0) }
        }
    }

    // y = 1
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.resultIsOne(): List<C> =
        listOf(cut(intArrayOf(), intArrayOf(), 1, 1), cut(intArrayOf(), intArrayOf(), -1, -1))

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.intPowerCuts(
        box: B,
        exponent: Int,
        anchor: T?,
    ): List<C> {
        if (box.isEmpty || box.isPoint) return emptyList()
        if (exponent == 0) return resultIsOne()
        if (exponent == 1) {
            return listOf(cut(intArrayOf(0), intArrayOf(1), -1, 0), cut(intArrayOf(0), intArrayOf(-1), 1, 0))
        }
        val factor = constant(BigFraction.ofLong(exponent.toLong()))
        val eval: (B) -> B = { intPower(it, exponent) }
        val deriv: (B) -> B = {
            val previous = if (exponent == Int.MIN_VALUE) quotient(intPower(it, exponent), it)
            else intPower(it, exponent - 1)
            multiply(factor, previous)
        }
        val even = (exponent and 1) == 0
        return when {
            exponent > 0 && !even -> sCurveCuts(box, anchor, convexBelowZero = false, eval, deriv)
            exponent > 0 || box.isPositive || (even && box.isNegative) -> convexCuts(box, anchor, eval, deriv)
            box.isNegative -> concaveCuts(box, anchor, eval, deriv)
            else -> emptyList()
        }
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.rationalPowerCuts(
        box: B,
        exponent: BigFraction,
        anchor: T?,
    ): List<C> {
        exponent.toIntExactOrNull()?.let { return intPowerCuts(box, it, anchor) }
        // An integral power that is too wide for an Int is real over negative bases too.
        if (exponent.isInteger && !box.isNonnegative) return emptyList()
        val valid = box.intersect(nonnegative)
        val eval: (B) -> B = { rationalPower(it, exponent) }
        val deriv: (B) -> B = { multiply(constant(exponent), rationalPower(it, exponent - BigFraction.ONE)) }
        return when {
            exponent > BigFraction.ONE || (exponent.signum() < 0 && valid.isPositive) ->
                convexCuts(valid, anchor, eval, deriv)
            exponent.signum() > 0 -> concaveCuts(valid, anchor, eval, deriv)
            else -> emptyList()
        }
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.expBaseCuts(
        box: B,
        base: BigFraction,
        anchor: T?,
    ): List<C> {
        if (base == BigFraction.ONE) return resultIsOne()
        val scale = log(constant(base))
        val eval: (B) -> B = { exp(multiply(it, scale)) }
        return convexCuts(box, anchor, eval, deriv = { multiply(scale, eval(it)) })
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.variablePowerCuts(
        base: B,
        exponent: B,
        anchor: List<T>?,
    ): List<C> {
        pointValue(exponent)?.let { return rationalPowerCuts(base, it, anchor?.getOrNull(0)) }
        if (!base.isPositive) return emptyList()
        pointValue(base)?.let { value ->
            return expBaseCuts(exponent, value, anchor?.getOrNull(1)).map { onOperand(it, 1) }
        }
        if (!base.isBounded || !exponent.isBounded) return emptyList()
        val x = anchorOrMidpoint(base, anchor?.getOrNull(0))
        val z = anchorOrMidpoint(exponent, anchor?.getOrNull(1))
        val image = variablePower(base, exponent)
        return stripCuts(
            base, exponent, x, z,
            at = variablePower(point(x), point(z)),
            slopes0 = multiply(multiply(exponent, image), reciprocal(base)),
            slopes1 = multiply(image, log(base)),
        )
    }

    // With t = tan(x), the derivative is 1 + t^2 and the curvature has the sign of t.
    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.tanCuts(box: B, anchor: T?): List<C> {
        if (!box.isBounded || box.isPoint) return emptyList()
        val eval: (B) -> B = { circular(CircularFunction.TAN, it) }
        val deriv: (B) -> B = { add(one, square(eval(it))) }
        val image = eval(box)
        return when {
            !image.isBounded -> emptyList()
            image.isNonnegative -> convexCuts(box, anchor, eval, deriv)
            image.isNonpositive -> concaveCuts(box, anchor, eval, deriv)
            else -> stripCuts(box, anchor, add(one, square(image)), eval)
        }
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.atan2Cuts(
        op: NonlinearOperator.Atan2,
        ordinate: B,
        abscissa: B,
        anchor: List<T>?,
    ): List<C> {
        if (!ordinate.isBounded || !abscissa.isBounded) return emptyList()
        // Smooth away from the branch cut {y = 0, x <= 0}.
        if (!abscissa.isPositive && ordinate.containsZero) return emptyList()
        val y = anchorOrMidpoint(ordinate, anchor?.getOrNull(0))
        val x = anchorOrMidpoint(abscissa, anchor?.getOrNull(1))
        val radius = add(square(ordinate), square(abscissa))
        return stripCuts(
            ordinate, abscissa, y, x,
            at = atan2(op, point(y), point(x)),
            slopes0 = quotient(abscissa, radius),
            slopes1 = quotient(ordinate.negate(), radius),
        )
    }

    private fun <T : Any, B : OperandBox<B>, C : Any> BoxArithmetic<T, B, C>.normCuts(
        args: List<B>,
        anchor: List<T>?,
    ): List<C> {
        val cuts = ArrayList<C>(2 * args.size + 2)
        for (i in args.indices) {
            cuts += cut(intArrayOf(i), intArrayOf(1), -1, 0)
            cuts += cut(intArrayOf(i), intArrayOf(-1), -1, 0)
        }
        normSupport(args, anchor)?.let(cuts::add)
        // For sign-definite coordinates, y <= sum_i |x_i| is linear.
        if (args.all { it.isNonnegative || it.isNonpositive }) {
            val signs = IntArray(args.size) { if (args[it].isNonnegative) -1 else 1 }
            cuts += cut(IntArray(args.size) { it }, signs, 1, 0)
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
