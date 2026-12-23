package com.eignex.klause.arithmetic.real

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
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
    var polls = 0
    val stop = ExecutionControl { ++polls > 100000 }
    return try {
        val arithmetic = ExactRealArithmetic(
            TranscendentalArithmetic(stop, maximumWork = 100000),
            AlgebraicArithmetic(PolynomialArithmetic(stop)),
        )
        val enclosure = arithmetic.enclose(this, 16)
        enclosure.lower.toDouble() / 2 + enclosure.upper.toDouble() / 2
    } catch (_: PolynomialInterrupted) {
        Double.NaN
    } catch (_: PolynomialResourceLimit) {
        Double.NaN
    } catch (_: TranscendentalInterrupted) {
        Double.NaN
    } catch (_: TranscendentalResourceLimit) {
        Double.NaN
    } catch (_: RealCertificationUnavailable) {
        Double.NaN
    } catch (_: RealDomainInvalid) {
        Double.NaN
    }
}

/** Certified comparison; null means the available exact identities and enclosures did not decide it. */
fun ExactRealValue.compareExactly(other: ExactRealValue): Int? {
    var polls = 0
    val stop = ExecutionControl { ++polls > 100000 }
    return try {
        ExactRealArithmetic(
            TranscendentalArithmetic(stop, maximumWork = 100000),
            AlgebraicArithmetic(PolynomialArithmetic(stop)),
        ).compare(this, other)
    } catch (_: PolynomialInterrupted) {
        null
    } catch (_: PolynomialResourceLimit) {
        null
    } catch (_: TranscendentalInterrupted) {
        null
    } catch (_: TranscendentalResourceLimit) {
        null
    } catch (_: RealCertificationUnavailable) {
        null
    } catch (_: RealDomainInvalid) {
        null
    }
}
