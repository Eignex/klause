package com.eignex.klause.arithmetic.nonlinear

// Products and positive integer powers of boxes, and the operands that a result leaves them. The endpoints and the
// rounding belong to the implementation, so the same steps serve outward binary64, exact rationals and integers.
internal abstract class MonomialBoxArithmetic<B : OperandBox<B>> {
    abstract val empty: B
    abstract val nonnegative: B

    abstract fun multiply(a: B, b: B): B
    abstract fun square(box: B): B
    abstract fun quotient(numerator: B, denominator: B): B

    // `box^exponent` for a positive exponent under which the power increases over the whole box.
    protected abstract fun increasingPower(box: B, exponent: Int): B

    // The nonnegative `degree`-th root of a nonnegative box.
    abstract fun root(box: B, degree: Int): B

    fun positivePower(box: B, exponent: Int): B = when {
        exponent == 1 -> box
        exponent == 2 -> square(box)
        (exponent and 1) == 0 -> increasingPower(box.magnitude(), exponent)
        else -> increasingPower(box, exponent)
    }

    // The part of [arg] that a positive power can map into [image].
    fun positivePowerPreimage(arg: B, exponent: Int, image: B): B = when {
        exponent == 1 -> image
        (exponent and 1) == 0 -> withMagnitude(arg, root(image.intersect(nonnegative), exponent))
        else -> root(image.intersect(nonnegative), exponent)
            .hull(root(image.negate().intersect(nonnegative), exponent).negate())
    }

    fun withMagnitude(box: B, magnitude: B): B =
        box.intersect(magnitude).hull(box.intersect(magnitude.negate()))

    // The part of [target] that some value of [other] multiplies into [image]. A zero factor leaves the other one free
    // when the product can be zero.
    open fun productOperand(target: B, other: B, image: B): B =
        if (other.containsZero && image.containsZero) target else target.intersect(quotient(image, other))

    // [productOperand] over the positive and the negative divisors apart, so that a divisor of both signs bounds the
    // target too.
    protected fun productOperandBySign(target: B, other: B, image: B): B {
        if (other.containsZero && image.containsZero) return target
        val byPositive = quotient(image, other.intersect(nonnegative))
        val byNegative = quotient(image.negate(), other.negate().intersect(nonnegative))
        return target.intersect(byPositive).hull(target.intersect(byNegative))
    }
}
