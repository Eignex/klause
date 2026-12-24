package com.eignex.klause.arithmetic.real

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

/** Numerical view for display or learning features; NaN means an enclosure was unavailable. */
fun ExactRealValue.approximate(): Double {
    rational?.let { return it.toDouble() }
    return withinAllowance(Double.NaN) { arithmetic ->
        val enclosure = arithmetic.enclose(this, 16)
        enclosure.lower.toDouble() / 2 + enclosure.upper.toDouble() / 2
    }
}

/** Certified comparison; null means the available exact identities and enclosures did not decide it. */
fun ExactRealValue.compareExactly(other: ExactRealValue): Int? = withinAllowance(null) { it.compare(this, other) }

private inline fun <T> withinAllowance(withheld: T, block: (ExactRealArithmetic) -> T): T {
    var polls = 0
    val stop = ExecutionControl { ++polls > 100000 }
    return certifiedOr(withheld, invalid = withheld) {
        block(
            ExactRealArithmetic(
                TranscendentalArithmetic(stop, maximumWork = 100000),
                AlgebraicArithmetic(PolynomialArithmetic(stop)),
            ),
        )
    }
}
