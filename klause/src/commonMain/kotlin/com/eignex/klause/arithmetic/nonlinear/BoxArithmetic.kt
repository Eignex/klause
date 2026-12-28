package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.util.CircularFunction
import com.eignex.util.numbers.BigFraction

private val HALF = BigFraction.of(1L, 2L)

// What the operator table needs to know about an interval, whatever its endpoints are made of.
internal interface OperandBox<B : OperandBox<B>> {
    val isEmpty: Boolean
    val isBounded: Boolean
    val isPoint: Boolean
    val isZero: Boolean
    val containsZero: Boolean
    val isPositive: Boolean
    val isNegative: Boolean
    val isNonnegative: Boolean
    val isNonpositive: Boolean

    fun isBelow(other: B): Boolean
    fun intersect(other: B): B
    fun hull(other: B): B
    fun negate(): B

    // This box with its upper side opened.
    fun openAbove(): B

    // This box with its lower side opened.
    fun openBelow(): B
    fun magnitude(): B
    fun minWith(other: B): B
    fun maxWith(other: B): B
}

// Outward arithmetic behind [NonlinearFunctionTable]: boxes [B] with endpoints [T], and affine cuts [C] over them.
//
// Every function encloses its image. A point argument is a degenerate box, and an argument outside the domain of a
// function yields the empty box. The numerical and the exact arithmetic each implement the primitives; everything
// that follows from them is defined once here and in the table.
internal abstract class BoxArithmetic<T : Any, B : OperandBox<B>, C : Any> {
    abstract val empty: B
    abstract val entire: B
    abstract val zero: B
    abstract val one: B
    abstract val unit: B
    abstract val nonnegative: B
    abstract val pi: B
    abstract val halfPi: B

    abstract fun step()
    abstract fun point(value: T): B
    abstract fun constant(value: BigFraction): B
    abstract fun anchorOrMidpoint(box: B, anchor: T?): T

    // The value of a point box, or null for any other box.
    abstract fun pointValue(box: B): BigFraction?

    abstract fun add(a: B, b: B): B
    abstract fun multiply(a: B, b: B): B
    abstract fun square(box: B): B
    abstract fun reciprocal(box: B): B
    abstract fun quotient(numerator: B, denominator: B): B
    abstract fun sqrt(box: B): B

    // `box^exponent` for a positive exponent under which the power increases over the whole box.
    protected abstract fun increasingPower(box: B, exponent: Int): B

    // The nonnegative `degree`-th root of a nonnegative box.
    abstract fun root(box: B, degree: Int): B

    // Encloses the even or the odd integers of a box.
    protected abstract fun integers(box: B, odd: Boolean): B

    abstract fun exp(box: B): B
    abstract fun log(box: B): B
    abstract fun logistic(box: B): B
    abstract fun logisticInverse(image: B): B
    abstract fun sinh(box: B): B
    abstract fun cosh(box: B): B
    abstract fun tanh(box: B): B
    abstract fun asinh(box: B): B
    abstract fun acosh(box: B): B
    abstract fun atanh(box: B): B
    abstract fun circular(function: CircularFunction, box: B): B
    abstract fun atan2(op: NonlinearOperator.Atan2, ordinate: B, abscissa: B): B

    // The part of `arg` that a periodic function can map into `image`.
    abstract fun periodicPreimage(function: CircularFunction, arg: B, image: B): B

    fun subtract(a: B, b: B): B = add(a, b.negate())

    fun intPower(box: B, exponent: Int): B = when {
        box.isEmpty -> empty
        exponent == 0 -> one
        exponent == 1 -> box
        exponent == 2 -> square(box)
        exponent == Int.MIN_VALUE -> reciprocal(multiply(intPower(box, Int.MAX_VALUE), box))
        exponent < 0 -> reciprocal(intPower(box, -exponent))
        (exponent and 1) == 0 -> increasingPower(box.magnitude(), exponent)
        else -> increasingPower(box, exponent)
    }

    // A fractional power is real only over nonnegative bases.
    fun rationalPower(box: B, exponent: BigFraction): B {
        if (box.isEmpty) return empty
        exponent.toIntExactOrNull()?.let { return intPower(box, it) }
        if (exponent == HALF) return sqrt(box)
        return nonnegativePower(box.intersect(nonnegative), constant(exponent))
    }

    // sign(x) * |x|^exponent for a positive exponent.
    fun signedPower(box: B, exponent: BigFraction): B {
        val right = rationalPower(box.intersect(nonnegative), exponent)
        val left = rationalPower(box.negate().intersect(nonnegative), exponent)
        return right.hull(left.negate())
    }

    fun variablePower(base: B, exponent: B): B {
        if (base.isEmpty || exponent.isEmpty) return empty
        if (exponent.isZero || base == one) return one
        pointValue(exponent)?.toIntExactOrNull()?.let { return intPower(base, it) }
        val image = nonnegativePower(base.intersect(nonnegative), exponent)
        if (base.isNonnegative) return image
        return image.hull(negativeBasePower(base.intersect(zero.openBelow()), exponent))
    }

    // A nonpositive base has a real power only at integral exponents, whose parity decides the sign.
    private fun negativeBasePower(base: B, exponent: B): B {
        val magnitude = base.negate()
        fun over(integers: B): B {
            val integer = pointValue(integers)?.toIntExactOrNull()
            return if (integer != null) intPower(magnitude, integer) else nonnegativePower(magnitude, integers)
        }
        return over(integers(exponent, odd = false)).hull(over(integers(exponent, odd = true)).negate())
    }

    private fun nonnegativePower(base: B, exponent: B): B {
        if (base.isEmpty || exponent.isEmpty) return empty
        if (base.isZero) {
            return if (exponent.isNegative) empty else if (exponent.isPositive) zero else zero.hull(one)
        }
        val image = exp(multiply(exponent, log(base)))
        return when {
            base.isPositive -> image
            exponent.isNegative -> image.openAbove()
            else -> image.hull(zero)
        }
    }

    fun expBase(box: B, base: BigFraction): B =
        if (base == BigFraction.ONE && !box.isEmpty) one else exp(multiply(box, log(constant(base))))

    fun logBase(box: B, base: BigFraction): B {
        val image = log(box)
        if (image.isEmpty) return empty
        val scale = log(constant(base))
        return if (scale.containsZero) entire else quotient(image, scale)
    }

    // The affine cut `sum coefficients[k] * x[operands[k]] + result * y <= rhs`.
    abstract fun cut(operands: IntArray, coefficients: IntArray, result: Int, rhs: Int): C

    // `cut` with every operand renumbered to `operand`.
    abstract fun onOperand(cut: C, operand: Int): C

    abstract fun squareCuts(box: B, anchor: T?): List<C>
    abstract fun productCuts(left: B, right: B): List<C>
    abstract fun quotientCuts(numerator: B, denominator: B, image: B): List<C>
    abstract fun expCuts(box: B, anchor: T?): List<C>
    abstract fun logCuts(box: B, anchor: T?): List<C>
    abstract fun waveCuts(function: CircularFunction, box: B, anchor: T?): List<C>
    abstract fun atanCuts(box: B, anchor: T?): List<C>

    // The secant of a convex function, which lies above it over a bounded box.
    abstract fun secantAbove(box: B, eval: (B) -> B): C?

    // A plane through the origin that supports the Euclidean norm from below.
    abstract fun normSupport(args: List<B>, anchor: List<T>?): C?

    // Tangents and the secant of a function that is convex over the box. An unbounded derivative yields no tangent.
    abstract fun convexCuts(box: B, anchor: T?, eval: (B) -> B, deriv: (B) -> B): List<C>
    abstract fun concaveCuts(box: B, anchor: T?, eval: (B) -> B, deriv: (B) -> B): List<C>

    // Estimators of a function whose curvature changes sign at zero.
    abstract fun sCurveCuts(box: B, anchor: T?, convexBelowZero: Boolean, eval: (B) -> B, deriv: (B) -> B): List<C>

    // The strip around the line through the anchor that the mean value theorem allows for slopes in `slopes`.
    abstract fun stripCuts(box: B, anchor: T?, slopes: B, eval: (B) -> B): List<C>

    // The two-operand form of [stripCuts] through `(a0, a1)`, where the function takes a value in `at`.
    abstract fun stripCuts(x0: B, x1: B, a0: T, a1: T, at: B, slopes0: B, slopes1: B): List<C>
}
