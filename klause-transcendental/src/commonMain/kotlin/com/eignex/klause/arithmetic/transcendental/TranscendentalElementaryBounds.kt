package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.klause.arithmetic.nonlinear.exactQuotientBox
import com.eignex.klause.arithmetic.nonlinear.exactSqrtPoint
import com.eignex.util.numbers.BigFraction

private val HALF = BigFraction.of(1L, 2L)
private val TWO = BigFraction.ofLong(2L)

internal fun TranscendentalArithmetic.exactLogBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val upper = box.upper
    if (upper != null && upper.signum() <= 0) return ExactBox.EMPTY
    val lo = box.lower?.takeIf { it.signum() > 0 }?.let { log(RationalEnclosure.point(it), terms).lower }
    val hi = upper?.let { log(RationalEnclosure.point(it), terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactLogisticInverse(image: ExactBox, terms: Int): ExactBox {
    if (image.isEmpty) return ExactBox.EMPTY
    val lower = image.lower
    val upper = image.upper
    if (upper != null && upper.signum() <= 0) return ExactBox.EMPTY
    if (lower != null && lower >= BigFraction.ONE) return ExactBox.EMPTY
    val lo = lower?.takeIf { it.signum() > 0 }?.let { y ->
        val odds = divide(y, add(BigFraction.ONE, y.negated()))
        log(RationalEnclosure.point(odds), terms).lower
    }
    val hi = upper?.takeIf { it < BigFraction.ONE }?.let { y ->
        val odds = divide(y, add(BigFraction.ONE, y.negated()))
        log(RationalEnclosure.point(odds), terms).upper
    }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactSinhPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ZERO)
    val ep = exp(RationalEnclosure.point(x), terms)
    val em = exp(RationalEnclosure.point(x.negated()), terms)
    multiply(add(ep, negate(em)), RationalEnclosure.point(HALF))
}

internal fun TranscendentalArithmetic.exactCoshPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ONE)
    val a = x.abs()
    val ep = exp(RationalEnclosure.point(a), terms)
    val em = exp(RationalEnclosure.point(a.negated()), terms)
    val raw = multiply(add(ep, em), RationalEnclosure.point(HALF))
    val lo = if (raw.lower < BigFraction.ONE) BigFraction.ONE else raw.lower
    RationalEnclosure(lo, if (raw.upper < lo) lo else raw.upper)
}

internal fun TranscendentalArithmetic.exactTanhPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ZERO)
    if (x.signum() < 0) return@operation negate(exactTanhPoint(x.negated(), terms))
    val e2 = exp(RationalEnclosure.point(multiply(TWO, x).negated()), terms)
    val lo = divide(add(BigFraction.ONE, e2.upper.negated()), add(BigFraction.ONE, e2.upper))
    val hi = divide(add(BigFraction.ONE, e2.lower.negated()), add(BigFraction.ONE, e2.lower))
    val clampedLo = if (lo.signum() < 0) BigFraction.ZERO else lo
    val clampedHi = if (hi > BigFraction.ONE) BigFraction.ONE else if (hi > x) x else hi
    RationalEnclosure(clampedLo, if (clampedHi < clampedLo) clampedLo else clampedHi)
}

internal fun TranscendentalArithmetic.exactAsinhPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ZERO)
    if (x.signum() < 0) return@operation negate(exactAsinhPoint(x.negated(), terms))
    val root = exactSqrtPoint(add(multiply(x, x), BigFraction.ONE), terms)
    log(add(RationalEnclosure.point(x), root), terms)
}

internal fun TranscendentalArithmetic.exactAcoshPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    require(x >= BigFraction.ONE)
    if (x == BigFraction.ONE) return@operation RationalEnclosure.point(BigFraction.ZERO)
    val root = exactSqrtPoint(add(multiply(x, x), BigFraction.MINUS_ONE), terms)
    val res = log(add(RationalEnclosure.point(x), root), terms)
    val lo = if (res.lower.signum() < 0) BigFraction.ZERO else res.lower
    RationalEnclosure(lo, if (res.upper < lo) lo else res.upper)
}

internal fun TranscendentalArithmetic.exactAcoshBox(box: ExactBox, terms: Int): ExactBox {
    val valid = box.intersect(ExactBox(BigFraction.ONE, null))
    if (valid.isEmpty) return ExactBox.EMPTY
    val lo = exactAcoshPoint(checkNotNull(valid.lower), terms).lower
    val hi = valid.upper?.let { exactAcoshPoint(it, terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactAtanhPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    require(x > BigFraction.MINUS_ONE && x < BigFraction.ONE)
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ZERO)
    val ratio = divide(add(BigFraction.ONE, x), add(BigFraction.ONE, x.negated()))
    multiply(log(RationalEnclosure.point(ratio), terms), RationalEnclosure.point(HALF))
}

internal fun TranscendentalArithmetic.exactAtanhBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lower = box.lower
    val upper = box.upper
    if (upper != null && upper <= BigFraction.MINUS_ONE) return ExactBox.EMPTY
    if (lower != null && lower >= BigFraction.ONE) return ExactBox.EMPTY
    val lo = lower?.takeIf { it > BigFraction.MINUS_ONE }?.let { exactAtanhPoint(it, terms).lower }
    val hi = upper?.takeIf { it < BigFraction.ONE }?.let { exactAtanhPoint(it, terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactTanBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val enc = box.toEnclosure() ?: return ExactBox.ENTIRE
    val cosEnc = cos(enc, terms)
    if (cosEnc.contains(BigFraction.ZERO)) return ExactBox.ENTIRE
    val sinLo = sin(RationalEnclosure.point(enc.lower), terms)
    val cosLo = cos(RationalEnclosure.point(enc.lower), terms)
    val sinHi = sin(RationalEnclosure.point(enc.upper), terms)
    val cosHi = cos(RationalEnclosure.point(enc.upper), terms)
    if (cosLo.contains(BigFraction.ZERO) || cosHi.contains(BigFraction.ZERO)) return ExactBox.ENTIRE
    val lo = multiply(sinLo, reciprocal(cosLo)).lower
    val hi = multiply(sinHi, reciprocal(cosHi)).upper
    return if (lo <= hi) ExactBox(lo, hi) else ExactBox.ENTIRE
}

internal fun TranscendentalArithmetic.exactAtan2Box(
    ord: ExactBox,
    abs: ExactBox,
    terms: Int,
): ExactBox {
    if (ord.isEmpty || abs.isEmpty) return ExactBox.EMPTY
    val piEnc = pi(terms)
    val halfPi = multiply(piEnc, RationalEnclosure.point(HALF))
    val defaultRange = ExactBox(piEnc.upper.negated(), piEnc.upper)
    val oLo = ord.lower
    val oHi = ord.upper
    val aLo = abs.lower
    val aHi = abs.upper
    // Right half-plane (abscissa > 0): atan(y / x) in (-pi/2, pi/2)
    if (aLo != null && aLo.signum() > 0) {
        val ratio = exactQuotientBox(ord, abs)
        val lo = ratio.lower?.let { atan(RationalEnclosure.point(it), terms).lower } ?: halfPi.upper.negated()
        val hi = ratio.upper?.let { atan(RationalEnclosure.point(it), terms).upper } ?: halfPi.upper
        return ExactBox(lo, hi)
    }
    // Upper half-plane (ordinate > 0): (0, pi)
    if (oLo != null && oLo.signum() > 0) {
        val ratio = exactQuotientBox(abs, ord) // x / y, angle = pi/2 - atan(x/y)
        val lo = ratio.upper?.let { add(halfPi.lower, atan(RationalEnclosure.point(it), terms).upper.negated()) }
            ?: BigFraction.ZERO
        val hi = ratio.lower?.let { add(halfPi.upper, atan(RationalEnclosure.point(it), terms).lower.negated()) }
            ?: piEnc.upper
        return ExactBox(if (lo.signum() < 0) BigFraction.ZERO else lo, if (hi > piEnc.upper) piEnc.upper else hi)
    }
    // Lower half-plane (ordinate < 0): (-pi, 0)
    if (oHi != null && oHi.signum() < 0) {
        return exactAtan2Box(ord.negate(), abs, terms).negate()
    }
    return defaultRange
}
