package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.ceilRoot
import com.eignex.klause.arithmetic.floorRoot
import com.eignex.klause.util.powerBySquaring
import com.eignex.util.numbers.BigFraction

// Boxes that stand for their integers, so every result rounds inward to whole ends. An end wider than [maxBits] bits
// is opened, which keeps the powers of wide ends cheap and only widens the box.
internal class IntegerBoxArithmetic(private val maxBits: Int, private val step: () -> Unit) :
    MonomialBoxArithmetic<ExactBox>() {
    override val empty: ExactBox get() = ExactBox.EMPTY
    override val nonnegative: ExactBox get() = ExactBox.NONNEGATIVE

    fun clamp(box: ExactBox): ExactBox =
        if (box.isEmpty) ExactBox.EMPTY else ExactBox(box.lower?.takeIf { fits(it) }, box.upper?.takeIf { fits(it) })

    @Suppress("ReturnCount")
    override fun multiply(a: ExactBox, b: ExactBox): ExactBox {
        if (a === ExactBox.ONE) return b
        if (b === ExactBox.ONE) return a
        step()
        return boxProduct(a, b) { left, right -> multiply(left, right) }
    }

    override fun square(box: ExactBox): ExactBox = increasingPower(box.magnitude(), 2)

    override fun increasingPower(box: ExactBox, exponent: Int): ExactBox =
        if (box.isEmpty) ExactBox.EMPTY
        else ExactBox(box.lower?.let { power(it, exponent) }, box.upper?.let { power(it, exponent) })

    override fun root(box: ExactBox, degree: Int): ExactBox = if (box.isEmpty) ExactBox.EMPTY else ExactBox(
        box.lower?.let { BigFraction.ofInteger(ceilRoot(it.num, degree, step)) },
        box.upper?.let { BigFraction.ofInteger(floorRoot(it.num, degree, step)) },
    )

    override fun quotient(numerator: ExactBox, denominator: ExactBox): ExactBox =
        quotientByPositive(numerator, denominator.intersect(POSITIVE))
            .hull(quotientByPositive(numerator.negate(), denominator.negate().intersect(POSITIVE)))

    override fun productOperand(target: ExactBox, other: ExactBox, image: ExactBox): ExactBox =
        productOperandBySign(target, other, image)

    private fun quotientByPositive(numerator: ExactBox, divisor: ExactBox): ExactBox {
        if (numerator.isEmpty || divisor.isEmpty) return ExactBox.EMPTY
        return ExactBox(
            numerator.lower?.let { leastQuotient(it, divisor) },
            numerator.upper?.let { leastQuotient(it.negated(), divisor).negated() },
        )
    }

    // The least integer that some positive divisor multiplies to at least [value].
    private fun leastQuotient(value: BigFraction, divisor: ExactBox): BigFraction {
        val by = if (value.signum() > 0) divisor.upper else divisor.lower
        return if (by == null) BigFraction.ONE else (value * by.reciprocal()).ceil()
    }

    private fun fits(value: BigFraction): Boolean = value.maxBitLength() <= maxBits

    // Null when the product of two nonzero integers is too wide.
    private fun multiply(a: BigFraction, b: BigFraction): BigFraction? =
        if (a.maxBitLength() + b.maxBitLength() - 1 > maxBits) null else (a * b).takeIf { fits(it) }

    @Suppress("ReturnCount")
    private fun power(base: BigFraction, exponent: Int): BigFraction? {
        if (base.isZero || base == BigFraction.ONE) return base
        if ((base.maxBitLength() - 1).toLong() * exponent + 1L > maxBits) return null
        return powerBySquaring(base, BigFraction.ONE, exponent, step) { a, b -> multiply(a, b) ?: return null }
    }

    private companion object {
        val POSITIVE = ExactBox(BigFraction.ONE, null)
    }
}
