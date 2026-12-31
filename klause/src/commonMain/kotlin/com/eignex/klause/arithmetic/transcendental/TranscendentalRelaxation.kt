package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.util.numbers.BigFraction

internal data class TranscendentalRelaxation(
    val domain: RationalEnclosure,
    val lowerSlope: BigFraction,
    val lowerIntercept: BigFraction,
    val upperSlope: BigFraction,
    val upperIntercept: BigFraction,
)

internal fun TranscendentalArithmetic.expRelaxation(
    domain: RationalEnclosure,
    anchor: BigFraction,
    terms: Int,
): TranscendentalRelaxation {
    require(domain.contains(anchor) && !domain.isPoint)
    val atAnchor = exp(RationalEnclosure.point(anchor), terms)
    val left = exp(RationalEnclosure.point(domain.lower), terms)
    val right = exp(RationalEnclosure.point(domain.upper), terms)
    val slope = divide(add(right.upper, left.upper.negated()), add(domain.upper, domain.lower.negated()))
    val leastFactor = add(BigFraction.ONE, add(domain.lower, anchor.negated()))
    val correction = if (leastFactor.signum() < 0) {
        multiply(add(atAnchor.upper, atAnchor.lower.negated()), leastFactor)
    } else BigFraction.ZERO
    return TranscendentalRelaxation(
        domain, atAnchor.lower,
        add(multiply(atAnchor.lower, add(BigFraction.ONE, anchor.negated())), correction),
        slope, add(left.upper, multiply(slope, domain.lower).negated()),
    )
}

internal fun TranscendentalArithmetic.logRelaxation(
    domain: RationalEnclosure,
    anchor: BigFraction,
    terms: Int,
): TranscendentalRelaxation {
    require(domain.lower.signum() > 0 && domain.contains(anchor) && !domain.isPoint)
    val atAnchor = log(RationalEnclosure.point(anchor), terms)
    val left = log(RationalEnclosure.point(domain.lower), terms)
    val right = log(RationalEnclosure.point(domain.upper), terms)
    val slope = divide(add(right.lower, left.lower.negated()), add(domain.upper, domain.lower.negated()))
    return TranscendentalRelaxation(
        domain, slope, add(left.lower, multiply(slope, domain.lower).negated()),
        divide(BigFraction.ONE, anchor), add(atAnchor.upper, BigFraction.MINUS_ONE),
    )
}

internal fun TranscendentalArithmetic.trigRelaxation(
    domain: RationalEnclosure,
    anchor: BigFraction,
    terms: Int,
    cosine: Boolean,
): TranscendentalRelaxation = execution.operation {
    require(domain.contains(anchor))
    val point = RationalEnclosure.point(anchor)
    val atAnchor = if (cosine) cos(point, terms) else sin(point, terms)
    val derivative = if (cosine) negate(sin(point, terms)) else cos(point, terms)
    taylorRelaxation(domain, anchor, atAnchor, derivative)
}

internal fun TranscendentalArithmetic.atanRelaxation(
    domain: RationalEnclosure,
    anchor: BigFraction,
    terms: Int,
): TranscendentalRelaxation = execution.operation {
    require(domain.contains(anchor))
    val atAnchor = atan(RationalEnclosure.point(anchor), terms)
    val derivative = divide(BigFraction.ONE, add(BigFraction.ONE, multiply(anchor, anchor)))
    taylorRelaxation(domain, anchor, atAnchor, RationalEnclosure.point(derivative))
}

// For these functions, the magnitude of the second derivative is at most one throughout the domain.
private fun TranscendentalArithmetic.taylorRelaxation(
    domain: RationalEnclosure,
    anchor: BigFraction,
    atAnchor: RationalEnclosure,
    derivative: RationalEnclosure,
): TranscendentalRelaxation {
    val left = add(anchor, domain.lower.negated())
    val right = add(domain.upper, anchor.negated())
    val radius = if (left >= right) left else right
    val slope = derivative.lower
    val slopeError = add(derivative.upper, slope.negated())
    val remainder = divide(multiply(radius, radius), BigFraction.ofLong(2))
    val base = multiply(slope, anchor).negated()
    return TranscendentalRelaxation(domain, slope,
        add(add(atAnchor.lower, base), add(multiply(left, slopeError), remainder).negated()),
        slope, add(add(atAnchor.upper, base), add(multiply(right, slopeError), remainder)))
}
