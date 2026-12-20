package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.lp.relaxation.forEachMcCormickPlane
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal const val DEFAULT_EXACT_TERMS = 8
private val EXACT_DYADIC_SCALE = BigFraction.ofLong(1L shl 32)
private val HALF = BigFraction.of(BIG_ONE, BIG_TWO)
private val TWO = BigFraction.ofLong(2L)

internal fun BigFraction.fitsExactLp(): Boolean =
    num.magnitudeBitLength() <= 4096 && den.magnitudeBitLength() <= 4096

internal fun TranscendentalArithmetic.roundOutward(value: BigFraction, upper: Boolean): BigFraction {
    val scaled = multiply(if (upper) value else value.negated(), EXACT_DYADIC_SCALE)
    val rounded = BigFraction.of(scaled.ceilInteger(), BIG_ONE)
    return divide(if (upper) rounded else rounded.negated(), EXACT_DYADIC_SCALE)
}

internal fun TranscendentalArithmetic.exactBoxAdd(a: ExactBox, b: ExactBox): ExactBox {
    if (a.isEmpty || b.isEmpty) return ExactBox.EMPTY
    val lo = if (a.lower != null && b.lower != null) add(a.lower, b.lower) else null
    val hi = if (a.upper != null && b.upper != null) add(a.upper, b.upper) else null
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactBoxMul(a: ExactBox, b: ExactBox): ExactBox {
    if (a.isEmpty || b.isEmpty) return ExactBox.EMPTY
    if ((a.isPoint && a.lower == BigFraction.ZERO) || (b.isPoint && b.lower == BigFraction.ZERO)) return ExactBox.ZERO
    val ea = a.toEnclosure()
    val eb = b.toEnclosure()
    if (ea != null && eb != null) return ExactBox.fromEnclosure(multiply(ea, eb))
    // Open-sided product when sign-definite.
    val aPos = a.lower != null && a.lower >= BigFraction.ZERO
    val aNeg = a.upper != null && a.upper <= BigFraction.ZERO
    val bPos = b.lower != null && b.lower >= BigFraction.ZERO
    val bNeg = b.upper != null && b.upper <= BigFraction.ZERO
    return when {
        aPos && bPos -> ExactBox(
            lower = multiply(requireNotNull(a.lower), requireNotNull(b.lower)),
            upper = if (a.upper != null && b.upper != null) multiply(a.upper, b.upper) else null,
        )
        aNeg && bNeg -> exactBoxMul(a.negate(), b.negate())
        aPos && bNeg -> exactBoxMul(a, b.negate()).negate()
        aNeg && bPos -> exactBoxMul(a.negate(), b).negate()
        else -> ExactBox.ENTIRE
    }
}

internal fun TranscendentalArithmetic.exactBoxSquare(box: ExactBox): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower
    val hi = box.upper
    val min = when {
        lo != null && lo > BigFraction.ZERO -> multiply(lo, lo)
        hi != null && hi < BigFraction.ZERO -> multiply(hi, hi)
        else -> BigFraction.ZERO
    }
    val max = if (lo != null && hi != null) {
        val a = multiply(lo, lo)
        val b = multiply(hi, hi)
        if (a >= b) a else b
    } else null
    return ExactBox(min, max)
}

internal fun TranscendentalArithmetic.exactReciprocalBox(box: ExactBox): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    if (box.isPoint && box.lower == BigFraction.ZERO) return ExactBox.EMPTY
    val lo = box.lower
    val hi = box.upper
    if (lo != null && lo.signum() > 0) {
        return ExactBox(
            lower = if (hi != null) divide(BigFraction.ONE, hi) else BigFraction.ZERO,
            upper = divide(BigFraction.ONE, lo),
        )
    }
    if (hi != null && hi.signum() < 0) {
        return ExactBox(
            lower = divide(BigFraction.ONE, hi),
            upper = if (lo != null) divide(BigFraction.ONE, lo) else BigFraction.ZERO,
        )
    }
    if (lo != null && lo.isZero) {
        return ExactBox(lower = if (hi != null) divide(BigFraction.ONE, hi) else BigFraction.ZERO, upper = null)
    }
    if (hi != null && hi.isZero) {
        return ExactBox(lower = null, upper = if (lo != null) divide(BigFraction.ONE, lo) else BigFraction.ZERO)
    }
    return ExactBox.ENTIRE
}

internal fun TranscendentalArithmetic.exactQuotientBox(num: ExactBox, den: ExactBox): ExactBox {
    if (num.isEmpty || den.isEmpty) return ExactBox.EMPTY
    if (den.isPoint && den.lower == BigFraction.ZERO) return ExactBox.EMPTY
    if (num.isPoint && num.lower == BigFraction.ZERO) return ExactBox.ZERO
    return exactBoxMul(num, exactReciprocalBox(den))
}

internal fun TranscendentalArithmetic.exactSqrtPoint(
    value: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    require(value.signum() >= 0) { "exactSqrt requires nonnegative input" }
    if (value.isZero || value == BigFraction.ONE) return@operation RationalEnclosure.point(value)
    // Scale value by 4^(-k) into [1/4, 4] for fast convergence.
    val bitDiff = value.num.magnitudeBitLength() - value.den.magnitudeBitLength()
    val halfShift = bitDiff / 2
    val scale = dyadicGrid(halfShift.toLong())
    val scaleSq = multiply(scale, scale)
    val reduced = divide(value, scaleSq)
    var lo = BigFraction.ZERO
    var hi = if (reduced > BigFraction.ONE) reduced else BigFraction.ONE
    if (hi < TWO) hi = TWO
    repeat(2 * terms + 8) {
        val mid = divide(add(lo, hi), TWO)
        val sq = multiply(mid, mid)
        when {
            sq < reduced -> lo = mid
            sq > reduced -> hi = mid
            else -> {
                val exact = multiply(mid, scale)
                return@operation RationalEnclosure.point(exact)
            }
        }
    }
    RationalEnclosure(multiply(lo, scale), multiply(hi, scale))
}

internal fun TranscendentalArithmetic.exactSqrtBox(box: ExactBox, terms: Int): ExactBox {
    val nonneg = box.intersect(ExactBox.NONNEGATIVE)
    if (nonneg.isEmpty) return ExactBox.EMPTY
    val lo = exactSqrtPoint(checkNotNull(nonneg.lower), terms).lower
    val hi = nonneg.upper?.let { exactSqrtPoint(it, terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactPositiveNthRootPoint(
    value: BigFraction,
    n: Int,
    terms: Int,
): RationalEnclosure = execution.operation {
    require(n >= 1 && value.signum() >= 0)
    if (value.isZero || value == BigFraction.ONE || n == 1) return@operation RationalEnclosure.point(value)
    if (n == 2) return@operation exactSqrtPoint(value, terms)
    val bitDiff = value.num.magnitudeBitLength() - value.den.magnitudeBitLength()
    val shift = bitDiff / n
    val scale = dyadicGrid(shift.toLong())
    val scalePow = power(RationalEnclosure.point(scale), n).lower
    val reduced = divide(value, scalePow)
    var lo = BigFraction.ZERO
    var hi = if (reduced > BigFraction.ONE) reduced else BigFraction.ONE
    if (hi < TWO) hi = TWO
    repeat(2 * terms + 8) {
        val mid = divide(add(lo, hi), TWO)
        val p = power(RationalEnclosure.point(mid), n).lower
        when {
            p < reduced -> lo = mid
            p > reduced -> hi = mid
            else -> return@operation RationalEnclosure.point(multiply(mid, scale))
        }
    }
    RationalEnclosure(multiply(lo, scale), multiply(hi, scale))
}

internal fun TranscendentalArithmetic.exactIntPowerBox(box: ExactBox, exponent: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    if (exponent == 0) return ExactBox.ONE
    if (exponent == 1) return box
    if (exponent == 2) return exactBoxSquare(box)
    if (exponent < 0) {
        val pos = if (exponent == Int.MIN_VALUE) {
            exactBoxMul(exactIntPowerBox(box, Int.MAX_VALUE), box)
        } else {
            exactIntPowerBox(box, -exponent)
        }
        return exactReciprocalBox(pos)
    }
    val even = (exponent and 1) == 0
    return if (even) {
        val lo = box.lower
        val hi = box.upper
        val near = when {
            lo != null && lo > BigFraction.ZERO -> lo
            hi != null && hi < BigFraction.ZERO -> hi.negated()
            else -> BigFraction.ZERO
        }
        val min = if (near.isZero) BigFraction.ZERO else power(RationalEnclosure.point(near), exponent).lower
        val max = if (lo != null && hi != null) {
            val a = if (lo.signum() < 0) lo.negated() else lo
            val b = if (hi.signum() < 0) hi.negated() else hi
            val far = if (a >= b) a else b
            power(RationalEnclosure.point(far), exponent).upper
        } else null
        ExactBox(min, max)
    } else {
        val min = box.lower?.let { power(RationalEnclosure.point(it), exponent).lower }
        val max = box.upper?.let { power(RationalEnclosure.point(it), exponent).upper }
        ExactBox(min, max)
    }
}

internal fun TranscendentalArithmetic.exactExpBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower?.let { exp(RationalEnclosure.point(it), terms).lower } ?: BigFraction.ZERO
    val hi = box.upper?.let { exp(RationalEnclosure.point(it), terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactLogBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    if (box.upper != null && box.upper.signum() <= 0) return ExactBox.EMPTY
    val lo = box.lower?.takeIf { it.signum() > 0 }?.let { log(RationalEnclosure.point(it), terms).lower }
    val hi = box.upper?.let { log(RationalEnclosure.point(it), terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactLogisticBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower?.let { logistic(RationalEnclosure.point(it), terms).lower } ?: BigFraction.ZERO
    val hi = box.upper?.let { logistic(RationalEnclosure.point(it), terms).upper } ?: BigFraction.ONE
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactLogisticInverse(image: ExactBox, terms: Int): ExactBox {
    if (image.isEmpty) return ExactBox.EMPTY
    if (image.upper != null && image.upper.signum() <= 0) return ExactBox.EMPTY
    if (image.lower != null && image.lower >= BigFraction.ONE) return ExactBox.EMPTY
    val lo = image.lower?.takeIf { it.signum() > 0 }?.let { y ->
        val odds = divide(y, add(BigFraction.ONE, y.negated()))
        log(RationalEnclosure.point(odds), terms).lower
    }
    val hi = image.upper?.takeIf { it < BigFraction.ONE }?.let { y ->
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

internal fun TranscendentalArithmetic.exactSinhBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower?.let { exactSinhPoint(it, terms).lower }
    val hi = box.upper?.let { exactSinhPoint(it, terms).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactCoshPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ONE)
    val a = if (x.signum() < 0) x.negated() else x
    val ep = exp(RationalEnclosure.point(a), terms)
    val em = exp(RationalEnclosure.point(a.negated()), terms)
    val raw = multiply(add(ep, em), RationalEnclosure.point(HALF))
    val lo = if (raw.lower < BigFraction.ONE) BigFraction.ONE else raw.lower
    RationalEnclosure(lo, if (raw.upper < lo) lo else raw.upper)
}

internal fun TranscendentalArithmetic.exactCoshBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower
    val hi = box.upper
    val near = when {
        lo != null && lo > BigFraction.ZERO -> lo
        hi != null && hi < BigFraction.ZERO -> hi.negated()
        else -> BigFraction.ZERO
    }
    val min = exactCoshPoint(near, terms).lower
    val max = if (lo != null && hi != null) {
        val a = if (lo.signum() < 0) lo.negated() else lo
        val b = if (hi.signum() < 0) hi.negated() else hi
        exactCoshPoint(if (a >= b) a else b, terms).upper
    } else null
    return ExactBox(min, max)
}

internal fun TranscendentalArithmetic.exactTanhPoint(
    x: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    if (x.isZero) return@operation RationalEnclosure.point(BigFraction.ZERO)
    if (x.signum() < 0) return@operation negate(exactTanhPoint(x.negated(), terms))
    val e2 = exp(RationalEnclosure.point(multiply(TWO, x).negated()), terms)
    val one = RationalEnclosure.point(BigFraction.ONE)
    val lo = divide(add(BigFraction.ONE, e2.upper.negated()), add(BigFraction.ONE, e2.upper))
    val hi = divide(add(BigFraction.ONE, e2.lower.negated()), add(BigFraction.ONE, e2.lower))
    val clampedLo = if (lo.signum() < 0) BigFraction.ZERO else lo
    val clampedHi = if (hi > BigFraction.ONE) BigFraction.ONE else if (hi > x) x else hi
    RationalEnclosure(clampedLo, if (clampedHi < clampedLo) clampedLo else clampedHi)
}

internal fun TranscendentalArithmetic.exactTanhBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower?.let { exactTanhPoint(it, terms).lower } ?: BigFraction.MINUS_ONE
    val hi = box.upper?.let { exactTanhPoint(it, terms).upper } ?: BigFraction.ONE
    return ExactBox(lo, hi)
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

internal fun TranscendentalArithmetic.exactAsinhBox(box: ExactBox, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    val lo = box.lower?.let { exactAsinhPoint(it, terms).lower }
    val hi = box.upper?.let { exactAsinhPoint(it, terms).upper }
    return ExactBox(lo, hi)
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
    if (box.upper != null && box.upper <= BigFraction.MINUS_ONE) return ExactBox.EMPTY
    if (box.lower != null && box.lower >= BigFraction.ONE) return ExactBox.EMPTY
    val lo = box.lower?.takeIf { it > BigFraction.MINUS_ONE }?.let { exactAtanhPoint(it, terms).lower }
    val hi = box.upper?.takeIf { it < BigFraction.ONE }?.let { exactAtanhPoint(it, terms).upper }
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

internal fun TranscendentalArithmetic.exactRationalPowerBox(
    box: ExactBox,
    exponent: BigFraction,
    terms: Int,
): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    if (exponent.isZero) return ExactBox.ONE
    if (exponent.den == BIG_ONE) {
        val intExp = runCatching { exponent.num.toLongExact() }.getOrNull()
        if (intExp != null && intExp in Int.MIN_VALUE..Int.MAX_VALUE) {
            return exactIntPowerBox(box, intExp.toInt())
        }
    }
    if (exponent.num == BIG_ONE && exponent.den == BIG_TWO) return exactSqrtBox(box, terms)
    val positive = exponent.signum() > 0
    val valid = box.intersect(ExactBox.NONNEGATIVE)
    if (valid.isEmpty) return ExactBox.EMPTY
    if (!positive && valid.upper != null && valid.upper.signum() <= 0) return ExactBox.EMPTY
    if (valid.isPoint && valid.lower == BigFraction.ZERO) return if (positive) ExactBox.ZERO else ExactBox.EMPTY
    val expPoint = ExactBox.point(exponent)
    if (valid.lower != null && valid.lower.signum() > 0) {
        return exactExpBox(exactBoxMul(expPoint, exactLogBox(valid, terms)), terms)
    }
    val logHi = valid.upper?.let { log(RationalEnclosure.point(it), terms).upper }
    return if (positive) {
        val hi = logHi?.let { exp(RationalEnclosure.point(multiply(exponent, it)), terms).upper }
        ExactBox(BigFraction.ZERO, hi)
    } else {
        val lo = logHi?.let { exp(RationalEnclosure.point(multiply(exponent, it)), terms).lower } ?: BigFraction.ZERO
        ExactBox(lo, null)
    }
}

internal fun TranscendentalArithmetic.exactSignedPowerBox(
    box: ExactBox,
    exponent: BigFraction,
    terms: Int,
): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    fun at(x: BigFraction): ExactBox = when (x.signum()) {
        0 -> ExactBox.ZERO
        1 -> exactRationalPowerBox(ExactBox.point(x), exponent, terms)
        else -> exactRationalPowerBox(ExactBox.point(x.negated()), exponent, terms).negate()
    }
    val lo = box.lower?.let { at(it).lower }
    val hi = box.upper?.let { at(it).upper }
    return ExactBox(lo, hi)
}

internal fun TranscendentalArithmetic.exactVariablePowerBox(
    base: ExactBox,
    exponent: ExactBox,
    terms: Int,
): ExactBox {
    if (base.isEmpty || exponent.isEmpty) return ExactBox.EMPTY
    if (exponent.isPoint && exponent.lower == BigFraction.ZERO) return ExactBox.ONE
    if (base.isPoint && base.lower == BigFraction.ONE) return ExactBox.ONE
    val expPoint = exponent.lower
    if (exponent.isPoint && expPoint != null && expPoint.den == BIG_ONE && expPoint.num.magnitudeBitLength() <= 30) {
        return exactIntPowerBox(base, expPoint.num.toLongExact().toInt())
    }
    var hull = ExactBox.EMPTY
    val nonneg = base.intersect(ExactBox.NONNEGATIVE)
    if (!nonneg.isEmpty) {
        hull = hull.hull(exactNonnegVariablePowerBox(nonneg, exponent, terms))
    }
    if (base.lower == null || base.lower.signum() < 0) {
        val neg = base.intersect(ExactBox(null, BigFraction.ZERO))
        hull = hull.hull(exactNegativeBaseVariablePowerBox(neg, exponent, terms))
    }
    return hull
}

private fun TranscendentalArithmetic.exactNonnegVariablePowerBox(
    nonneg: ExactBox,
    exponent: ExactBox,
    terms: Int,
): ExactBox {
    if (nonneg.isEmpty || exponent.isEmpty) return ExactBox.EMPTY
    if (nonneg.isPoint && nonneg.lower == BigFraction.ZERO) {
        return when {
            exponent.upper != null && exponent.upper.signum() < 0 -> ExactBox.EMPTY
            exponent.lower != null && exponent.lower.signum() > 0 -> ExactBox.ZERO
            else -> ExactBox(BigFraction.ZERO, BigFraction.ONE)
        }
    }
    if (nonneg.lower != null && nonneg.lower.signum() > 0) {
        return exactExpBox(exactBoxMul(exponent, exactLogBox(nonneg, terms)), terms)
    }
    return ExactBox.NONNEGATIVE
}

private fun TranscendentalArithmetic.exactNegativeBaseVariablePowerBox(
    neg: ExactBox,
    exponent: ExactBox,
    terms: Int,
): ExactBox {
    val absNeg = ExactBox(
        lower = if (neg.upper != null && neg.upper.signum() < 0) neg.upper.negated() else BigFraction.ZERO,
        upper = neg.lower?.negated(),
    )
    if (exponent.lower == null || exponent.upper == null) {
        val mag = exactNonnegVariablePowerBox(absNeg, exponent, terms)
        return if (mag.isEmpty) ExactBox.EMPTY else ExactBox(mag.upper?.negated(), mag.upper)
    }
    val kLoInt = exponent.lower.ceilInteger()
    val kHiInt = exponent.upper.negated().ceilInteger().unaryMinus()
    if (kLoInt > kHiInt) return ExactBox.EMPTY
    if (kLoInt == kHiInt && kLoInt.magnitudeBitLength() <= 30) {
        return exactIntPowerBox(neg, kLoInt.toLongExact().toInt())
    }
    val intExp = ExactBox(BigFraction.of(kLoInt, BIG_ONE), BigFraction.of(kHiInt, BIG_ONE))
    val mag = exactNonnegVariablePowerBox(absNeg, intExp, terms)
    if (mag.isEmpty) return ExactBox.EMPTY
    return ExactBox(mag.upper?.negated(), mag.upper)
}

internal fun TranscendentalArithmetic.exactExpBaseBox(box: ExactBox, base: BigFraction, terms: Int): ExactBox {
    if (box.isEmpty) return ExactBox.EMPTY
    if (base == BigFraction.ONE) return ExactBox.ONE
    val lnBase = ExactBox.fromEnclosure(log(RationalEnclosure.point(base), terms))
    return exactExpBox(exactBoxMul(box, lnBase), terms)
}

internal fun TranscendentalArithmetic.exactLogBaseBox(box: ExactBox, base: BigFraction, terms: Int): ExactBox {
    if (box.isEmpty || (box.upper != null && box.upper.signum() <= 0)) return ExactBox.EMPTY
    val lnBase = ExactBox.fromEnclosure(log(RationalEnclosure.point(base), terms))
    val lnX = exactLogBox(box, terms)
    if (lnX.isEmpty) return ExactBox.EMPTY
    return exactQuotientBox(lnX, lnBase)
}

internal fun TranscendentalArithmetic.exactBoundedLine(
    domain: RationalEnclosure,
    slope: BigFraction,
    intercept: BigFraction,
    upper: Boolean,
): ExactLinearCut? {
    fun build(s: BigFraction, b: BigFraction): ExactLinearCut? {
        if (!s.fitsExactLp() || !b.fitsExactLp()) return null
        return if (upper) {
            // y <= s*x + b  <=>  -s*x + y <= b
            ExactLinearCut(intArrayOf(0), listOf(s.negated()), BigFraction.ONE, b)
        } else {
            // y >= s*x + b  <=>  s*x - y <= -b
            ExactLinearCut(intArrayOf(0), listOf(s), BigFraction.MINUS_ONE, b.negated())
        }
    }
    val rounded = try {
        val rs = roundOutward(slope, upper = false)
        val delta = add(slope, rs.negated())
        val endpoint = if (upper) domain.upper else domain.lower
        val shifted = add(intercept, multiply(delta, endpoint))
        build(rs, roundOutward(shifted, upper))
    } catch (_: TranscendentalResourceLimit) {
        null
    }
    return rounded ?: build(slope, intercept)
}

internal fun TranscendentalArithmetic.exactConvexEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    eval: (BigFraction) -> RationalEnclosure,
    deriv: (BigFraction) -> RationalEnclosure,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    val cuts = ArrayList<ExactLinearCut>(4)
    val fLo = eval(domain.lower)
    val fHi = eval(domain.upper)
    // Secant upper bound: g(x) = f(x) - s*x is convex, so max on [lo, hi] is at endpoints.
    val span = add(domain.upper, domain.lower.negated())
    val slope = divide(add(fHi.upper, fLo.upper.negated()), span)
    val intLo = add(fLo.upper, multiply(slope, domain.lower).negated())
    val intHi = add(fHi.upper, multiply(slope, domain.upper).negated())
    val secInt = if (intLo >= intHi) intLo else intHi
    exactBoundedLine(domain, slope, secInt, upper = true)?.let(cuts::add)

    fun addTangent(at: BigFraction) {
        val fAt = eval(at)
        val dAt = deriv(at)
        val m = dAt.lower
        val dErr = add(dAt.upper, m.negated())
        val leftDist = add(at, domain.lower.negated())
        // For x >= at, dAt.lower*(x-at) <= f'(at)*(x-at); for x < at, error is at most dErr*(at - lo).
        val baseInt = add(fAt.lower, multiply(m, at).negated())
        val adjInt = add(baseInt, multiply(dErr, leftDist).negated())
        exactBoundedLine(domain, m, adjInt, upper = false)?.let(cuts::add)
    }

    val mid = divide(add(domain.lower, domain.upper), TWO)
    addTangent(mid)
    if (anchor != null && domain.contains(anchor) && anchor != mid) addTangent(anchor)
    return cuts
}

internal fun TranscendentalArithmetic.exactConcaveEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    eval: (BigFraction) -> RationalEnclosure,
    deriv: (BigFraction) -> RationalEnclosure,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    val cuts = ArrayList<ExactLinearCut>(4)
    val fLo = eval(domain.lower)
    val fHi = eval(domain.upper)
    val span = add(domain.upper, domain.lower.negated())
    val slope = divide(add(fHi.lower, fLo.lower.negated()), span)
    val intLo = add(fLo.lower, multiply(slope, domain.lower).negated())
    val intHi = add(fHi.lower, multiply(slope, domain.upper).negated())
    val secInt = if (intLo <= intHi) intLo else intHi
    exactBoundedLine(domain, slope, secInt, upper = false)?.let(cuts::add)

    fun addTangent(at: BigFraction) {
        val fAt = eval(at)
        val dAt = deriv(at)
        val m = dAt.lower
        val dErr = add(dAt.upper, m.negated())
        val rightDist = add(domain.upper, at.negated())
        // For x <= at, dAt.lower*(x-at) >= f'(at)*(x-at); for x > at, error is at most dErr*(hi - at).
        val baseInt = add(fAt.upper, multiply(m, at).negated())
        val adjInt = add(baseInt, multiply(dErr, rightDist))
        exactBoundedLine(domain, m, adjInt, upper = true)?.let(cuts::add)
    }

    val mid = divide(add(domain.lower, domain.upper), TWO)
    addTangent(mid)
    if (anchor != null && domain.contains(anchor) && anchor != mid) addTangent(anchor)
    return cuts
}

internal fun TranscendentalArithmetic.exactSCurveEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    convexBelowZero: Boolean,
    eval: (BigFraction) -> RationalEnclosure,
    deriv: (BigFraction) -> RationalEnclosure,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    if (domain.upper <= BigFraction.ZERO) {
        return if (convexBelowZero) exactConvexEstimators(box, anchor, eval, deriv)
        else exactConcaveEstimators(box, anchor, eval, deriv)
    }
    if (domain.lower >= BigFraction.ZERO) {
        return if (convexBelowZero) exactConcaveEstimators(box, anchor, eval, deriv)
        else exactConvexEstimators(box, anchor, eval, deriv)
    }
    if (!convexBelowZero) {
        val mirrored = exactSCurveEstimators(
            box, anchor, convexBelowZero = true,
            eval = { negate(eval(it)) },
            deriv = { negate(deriv(it)) },
        )
        return mirrored.map { ExactLinearCut(it.argIndices, it.argCoeffs, it.resultCoeff.negated(), it.rhs, it.strict) }
    }
    val cuts = ArrayList<ExactLinearCut>(2)
    val lo = domain.lower
    val hi = domain.upper
    val fLo = eval(lo)
    val f0 = eval(BigFraction.ZERO)
    val fHi = eval(hi)
    // Lower bound using tangent at midpoint of [lo, 0] (convex on [lo, 0], concave on [0, hi]).
    val tL = divide(lo, TWO)
    val ftL = eval(tL)
    val dtL = deriv(tL)
    val mL = dtL.lower
    val errL = multiply(add(dtL.upper, mL.negated()), add(tL, lo.negated()))
    val bLeft = add(add(ftL.lower, multiply(mL, tL).negated()), errL.negated())
    val bZero = f0.lower
    val bHi = add(fHi.lower, multiply(mL, hi).negated())
    var lowInt = if (bLeft <= bZero) bLeft else bZero
    if (bHi < lowInt) lowInt = bHi
    exactBoundedLine(domain, mL, lowInt, upper = false)?.let(cuts::add)

    // Upper bound using tangent at midpoint of [0, hi] (concave on [0, hi], convex on [lo, 0]).
    val tU = divide(hi, TWO)
    val ftU = eval(tU)
    val dtU = deriv(tU)
    val mU = dtU.lower
    val errU = multiply(add(dtU.upper, mU.negated()), add(hi, tU.negated()))
    val cRight = add(add(ftU.upper, multiply(mU, tU).negated()), errU)
    val cZero = f0.upper
    val cLo = add(fLo.upper, multiply(mU, lo).negated())
    var hiInt = if (cRight >= cZero) cRight else cZero
    if (cLo > hiInt) hiInt = cLo
    exactBoundedLine(domain, mU, hiInt, upper = true)?.let(cuts::add)
    return cuts
}

internal fun TranscendentalArithmetic.exactMvtStripEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    derivRange: RationalEnclosure,
    eval: (BigFraction) -> RationalEnclosure,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    val at = anchor?.takeIf { domain.contains(it) } ?: divide(add(domain.lower, domain.upper), TWO)
    val fAt = eval(at)
    val slope = divide(add(derivRange.lower, derivRange.upper), TWO)
    val dErr = add(derivRange.upper, slope.negated())
    val leftDist = add(at, domain.lower.negated())
    val rightDist = add(domain.upper, at.negated())
    val radius = if (leftDist >= rightDist) leftDist else rightDist
    val err = multiply(dErr, radius)
    val baseLo = add(add(fAt.lower, multiply(slope, at).negated()), err.negated())
    val baseHi = add(add(fAt.upper, multiply(slope, at).negated()), err)
    val cuts = ArrayList<ExactLinearCut>(2)
    exactBoundedLine(domain, slope, baseLo, upper = false)?.let(cuts::add)
    exactBoundedLine(domain, slope, baseHi, upper = true)?.let(cuts::add)
    return cuts
}

internal fun TranscendentalArithmetic.exactProductEstimators(left: ExactBox, right: ExactBox): List<ExactLinearCut> {
    if (left.isEmpty || right.isEmpty) return emptyList()
    if (left.isPoint) {
        val c = checkNotNull(left.lower)
        if (!c.fitsExactLp()) return emptyList()
        return listOf(
            ExactLinearCut(intArrayOf(1), listOf(c.negated()), BigFraction.ONE, BigFraction.ZERO),
            ExactLinearCut(intArrayOf(1), listOf(c), BigFraction.MINUS_ONE, BigFraction.ZERO),
        )
    }
    if (right.isPoint) {
        val c = checkNotNull(right.lower)
        if (!c.fitsExactLp()) return emptyList()
        return listOf(
            ExactLinearCut(intArrayOf(0), listOf(c.negated()), BigFraction.ONE, BigFraction.ZERO),
            ExactLinearCut(intArrayOf(0), listOf(c), BigFraction.MINUS_ONE, BigFraction.ZERO),
        )
    }
    val lLo = left.lower ?: return emptyList()
    val lHi = left.upper ?: return emptyList()
    val rLo = right.lower ?: return emptyList()
    val rHi = right.upper ?: return emptyList()
    val cuts = ArrayList<ExactLinearCut>(4)
    forEachMcCormickPlane(lLo, lHi, rLo, rHi) { a, b, upper ->
        val prod = multiply(a, b)
        if (!a.fitsExactLp() || !b.fitsExactLp() || !prod.fitsExactLp()) return@forEachMcCormickPlane
        cuts += if (upper) {
            ExactLinearCut(intArrayOf(0, 1), listOf(b.negated(), a.negated()), BigFraction.ONE, prod.negated())
        } else {
            ExactLinearCut(intArrayOf(0, 1), listOf(b, a), BigFraction.MINUS_ONE, prod)
        }
    }
    return cuts
}

internal fun TranscendentalArithmetic.exactQuotientEstimators(
    num: ExactBox,
    den: ExactBox,
    img: ExactBox,
): List<ExactLinearCut> {
    if (num.isEmpty || den.isEmpty || img.isEmpty) return emptyList()
    if (den.isPoint && den.lower != BigFraction.ZERO) {
        val d = checkNotNull(den.lower)
        if (!d.fitsExactLp()) return emptyList()
        return listOf(
            ExactLinearCut(intArrayOf(0), listOf(BigFraction.ONE), d.negated(), BigFraction.ZERO),
            ExactLinearCut(intArrayOf(0), listOf(BigFraction.MINUS_ONE), d, BigFraction.ZERO),
        )
    }
    val yLo = img.lower ?: return emptyList()
    val yHi = img.upper ?: return emptyList()
    val vLo = den.lower ?: return emptyList()
    val vHi = den.upper ?: return emptyList()
    val cuts = ArrayList<ExactLinearCut>(4)
    forEachMcCormickPlane(yLo, yHi, vLo, vHi) { y0, v0, upper ->
        val prod = multiply(y0, v0)
        if (!y0.fitsExactLp() || !v0.fitsExactLp() || !prod.fitsExactLp()) return@forEachMcCormickPlane
        cuts += if (upper) {
            ExactLinearCut(intArrayOf(0, 1), listOf(BigFraction.ONE, y0.negated()), v0.negated(), prod.negated())
        } else {
            ExactLinearCut(intArrayOf(0, 1), listOf(BigFraction.MINUS_ONE, y0), v0, prod)
        }
    }
    return cuts
}
