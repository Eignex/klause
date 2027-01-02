package com.eignex.klause.arithmetic.real

import com.eignex.klause.arithmetic.nonlinear.certifiedOr
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Capture an algebraic scalar as an exact real coordinate. */
fun AlgebraicReal.toExactRealValue(): ExactRealValue = ExactRealValue(ExactRealExpression.Algebraic(this))

/** Capture a rational scalar without a floating conversion. */
fun BigFraction.toExactRealValue(): ExactRealValue = AlgebraicArithmetic().rational(this).toExactRealValue()

/**
 * Numerical view for display or learning features; NaN means an enclosure was unavailable
 * or [cancellation] stopped it.
 */
fun ExactRealValue.approximate(cancellation: ExecutionControl = ExecutionControl.Never): Double {
    rational?.let { return it.toDouble() }
    return withinAllowance(cancellation, Double.NaN) { arithmetic ->
        val enclosure = arithmetic.enclose(this, 16)
        enclosure.lower.toDouble() / 2 + enclosure.upper.toDouble() / 2
    }
}

/**
 * Certified comparison; null means the available exact identities and enclosures did not
 * decide it before [cancellation].
 */
fun ExactRealValue.compareExactly(
    other: ExactRealValue,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Int? = withinAllowance(cancellation, null) { it.compare(this, other) }

private inline fun <T> withinAllowance(
    cancellation: ExecutionControl,
    withheld: T,
    block: (ExactRealArithmetic) -> T,
): T = certifiedOr(withheld, invalid = withheld) {
    block(
        ExactRealArithmetic(
            TranscendentalArithmetic(cancellation),
            AlgebraicArithmetic(PolynomialArithmetic(cancellation)),
        ),
    )
}
