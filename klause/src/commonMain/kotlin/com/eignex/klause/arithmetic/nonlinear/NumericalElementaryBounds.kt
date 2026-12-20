package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.arithmetic.transcendental.halfPiBounds
import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.arithmetic.transcendental.numericalLogarithmEndpoint
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.math.acosh
import kotlin.math.asinh
import kotlin.math.atanh
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.pow

internal val piBox = RealBox(halfPiBounds.lo * 2.0, halfPiBounds.hi * 2.0)
internal val halfPiBox = RealBox(halfPiBounds.lo, halfPiBounds.hi)

internal fun BigFraction.outwardRealBox(): RealBox {
    val d = toDouble()
    if (!d.isFinite()) return if (signum() >= 0) RealBox(Double.MAX_VALUE, Double.POSITIVE_INFINITY)
    else RealBox(Double.NEGATIVE_INFINITY, -Double.MAX_VALUE)
    val exact = BigFraction.ofDouble(d) ?: return RealBox(d.nextDown(), d.nextUp())
    val lo = if (exact > this) d.nextDown() else d
    val hi = if (exact < this) d.nextUp() else d
    return RealBox(lo, hi)
}

internal fun numericalReciprocalBox(box: RealBox): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    if (box.isPoint && box.lower == 0.0) return RealBox.EMPTY
    if (box.lower > 0.0) {
        return RealBox(divideLower(1.0, box.upper), divideUpper(1.0, box.lower))
    }
    if (box.upper < 0.0) {
        return RealBox(divideLower(1.0, box.upper), divideUpper(1.0, box.lower))
    }
    if (box.lower == 0.0) return RealBox(divideLower(1.0, box.upper), Double.POSITIVE_INFINITY)
    if (box.upper == 0.0) return RealBox(Double.NEGATIVE_INFINITY, divideUpper(1.0, box.lower))
    return RealBox.ENTIRE
}

internal fun numericalQuotientBox(num: RealBox, den: RealBox): RealBox {
    if (num.isEmpty || den.isEmpty) return RealBox.EMPTY
    if (den.isPoint && den.lower == 0.0) return RealBox.EMPTY
    if (num.isPoint && num.lower == 0.0) return RealBox.ZERO
    if (den.lower > 0.0 || den.upper < 0.0) {
        val d1 = divideLower(num.lower, den.lower)
        val d2 = divideLower(num.lower, den.upper)
        val d3 = divideLower(num.upper, den.lower)
        val d4 = divideLower(num.upper, den.upper)
        val u1 = divideUpper(num.lower, den.lower)
        val u2 = divideUpper(num.lower, den.upper)
        val u3 = divideUpper(num.upper, den.lower)
        val u4 = divideUpper(num.upper, den.upper)
        return RealBox(minOf(d1, d2, d3, d4), maxOf(u1, u2, u3, u4))
    }
    if (den.lower == 0.0) {
        return when {
            num.lower >= 0.0 -> RealBox(divideLower(num.lower, den.upper), Double.POSITIVE_INFINITY)
            num.upper <= 0.0 -> RealBox(Double.NEGATIVE_INFINITY, divideUpper(num.upper, den.upper))
            else -> RealBox.ENTIRE
        }
    }
    if (den.upper == 0.0) {
        return when {
            num.lower >= 0.0 -> RealBox(Double.NEGATIVE_INFINITY, divideUpper(num.lower, den.lower))
            num.upper <= 0.0 -> RealBox(divideLower(num.upper, den.lower), Double.POSITIVE_INFINITY)
            else -> RealBox.ENTIRE
        }
    }
    return RealBox.ENTIRE
}

internal fun numericalExpBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    if (box.isPoint && box.lower == 0.0) return RealBox.ONE
    val lo = if (box.lower ==
        0.0) 1.0 else if (box.lower.isFinite()) numericalExponential(box.lower, step).lower else 0.0
    val hi = when {
        box.upper == 0.0 -> 1.0
        box.upper.isFinite() -> numericalExponential(box.upper, step).upper
        else -> Double.POSITIVE_INFINITY
    }
    return RealBox(lo.coerceAtLeast(0.0), hi)
}

internal fun numericalLogBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty || box.upper <= 0.0) return RealBox.EMPTY
    if (box.isPoint && box.lower == 1.0) return RealBox.ZERO
    val lo = if (box.lower == 1.0) 0.0 else if (box.lower > 0.0 && box.lower.isFinite()) {
        numericalLogarithmEndpoint(box.lower, upper = false, step) ?: Double.NEGATIVE_INFINITY
    } else Double.NEGATIVE_INFINITY
    val hi = if (box.upper == 1.0) 0.0 else if (box.upper.isFinite()) {
        numericalLogarithmEndpoint(box.upper, upper = true, step) ?: Double.POSITIVE_INFINITY
    } else Double.POSITIVE_INFINITY
    return RealBox(lo, hi)
}

internal fun numericalLogisticPoint(x: Double, step: () -> Unit): RealBox {
    step()
    if (x == Double.NEGATIVE_INFINITY) return RealBox.ZERO
    if (x == Double.POSITIVE_INFINITY) return RealBox.ONE
    if (x == 0.0) return RealBox(0.5, 0.5)
    return if (x > 0.0) {
        val decay = numericalExponential(-x, step)
        val denomLo = (1.0 + decay.lower).nextDown().coerceAtLeast(1.0)
        val denomHi = (1.0 + decay.upper).nextUp()
        RealBox(divideLower(1.0, denomHi).coerceAtLeast(0.0), divideUpper(1.0, denomLo).coerceAtMost(1.0))
    } else {
        val e = numericalExponential(x, step)
        val lo = divideLower(e.lower, (1.0 + e.lower).nextUp()).coerceAtLeast(0.0)
        val hi = divideUpper(e.upper, (1.0 + e.upper).nextDown().coerceAtLeast(1.0)).coerceAtMost(1.0)
        RealBox(lo, hi)
    }
}

internal fun numericalLogisticBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    val lo = numericalLogisticPoint(box.lower, step).lower
    val hi = if (box.isPoint) {
        numericalLogisticPoint(box.lower, step).upper
    } else {
        numericalLogisticPoint(box.upper, step).upper
    }
    return RealBox(lo, hi)
}

internal fun numericalLogisticInverse(image: RealBox, step: () -> Unit): RealBox {
    if (image.isEmpty || image.upper <= 0.0 || image.lower >= 1.0) return RealBox.EMPTY
    val lo = if (image.lower > 0.0) {
        val oneMinus = (1.0 - image.lower).nextUp()
        val oddsLo = divideLower(image.lower, oneMinus)
        if (oddsLo > 0.0 && oddsLo.isFinite()) {
            numericalLogarithmEndpoint(oddsLo, upper = false, step) ?: Double.NEGATIVE_INFINITY
        } else Double.NEGATIVE_INFINITY
    } else Double.NEGATIVE_INFINITY
    val hi = if (image.upper < 1.0) {
        val oneMinus = (1.0 - image.upper).nextDown()
        if (oneMinus > 0.0) {
            val oddsHi = divideUpper(image.upper, oneMinus)
            if (oddsHi.isFinite()) {
                numericalLogarithmEndpoint(oddsHi, upper = true, step) ?: Double.POSITIVE_INFINITY
            } else Double.POSITIVE_INFINITY
        } else Double.POSITIVE_INFINITY
    } else Double.POSITIVE_INFINITY
    return RealBox(lo, hi)
}

internal fun numericalSinhPoint(x: Double, step: () -> Unit): RealBox {
    step()
    if (x == 0.0) return RealBox.ZERO
    if (x == Double.NEGATIVE_INFINITY) return RealBox(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY)
    if (x == Double.POSITIVE_INFINITY) return RealBox(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
    if (x < 0.0) return numericalSinhPoint(-x, step).negate()
    if (x >= 710.5) return RealBox(Double.MAX_VALUE, Double.POSITIVE_INFINITY)
    val ep = numericalExponential(x, step)
    val em = numericalExponential(-x, step)
    val rawLo = divideLower((ep.lower - em.upper).nextDown(), 2.0)
    val rawHi = divideUpper((ep.upper - em.lower).nextUp(), 2.0)
    // sinh(x) >= x for all x >= 0, which avoids cancellation loss near zero.
    val lo = maxOf(x, rawLo)
    val hi = if (x <= 1e-3) {
        val x2 = (x * x).nextUp()
        // For 0 <= x <= 1e-3, sinh(x) <= x * (1 + x^2 / 5).
        minOf(rawHi, (x * (1.0 + (x2 / 5.0).nextUp()).nextUp()).nextUp())
    } else rawHi
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalSinhBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    val lo = numericalSinhPoint(box.lower, step).lower
    val hi = if (box.isPoint) numericalSinhPoint(box.lower, step).upper else numericalSinhPoint(box.upper, step).upper
    return RealBox(lo, hi)
}

internal fun numericalCoshPoint(x: Double, step: () -> Unit): RealBox {
    step()
    val a = abs(x)
    if (a == 0.0) return RealBox.ONE
    if (!a.isFinite()) return RealBox(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY)
    if (a >= 710.5) return RealBox(Double.MAX_VALUE, Double.POSITIVE_INFINITY)
    val ep = numericalExponential(a, step)
    val em = numericalExponential(-a, step)
    val lo = divideLower((ep.lower + em.lower).nextDown(), 2.0).coerceAtLeast(1.0)
    val hi = divideUpper((ep.upper + em.upper).nextUp(), 2.0).coerceAtLeast(lo)
    return RealBox(lo, hi)
}

internal fun numericalCoshBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    val near = when {
        box.lower > 0.0 -> box.lower
        box.upper < 0.0 -> -box.upper
        else -> 0.0
    }
    val far = maxOf(abs(box.lower), abs(box.upper))
    val lo = numericalCoshPoint(near, step).lower
    val hi = numericalCoshPoint(far, step).upper
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalTanhPoint(x: Double, step: () -> Unit): RealBox {
    step()
    if (x == 0.0) return RealBox.ZERO
    if (x == Double.NEGATIVE_INFINITY) return RealBox(-1.0, -1.0)
    if (x == Double.POSITIVE_INFINITY) return RealBox(1.0, 1.0)
    if (x < 0.0) return numericalTanhPoint(-x, step).negate()
    if (x >= 20.0) {
        val e = numericalExponential(-2.0 * x, step)
        val lo = (1.0 - (2.0 * e.upper).nextUp()).nextDown().coerceAtLeast(0.0)
        return RealBox(lo, 1.0)
    }
    val twoX = (2.0 * x).nextDown()
    val twoXHi = (2.0 * x).nextUp()
    val eLo = numericalExponential(-twoXHi, step).lower
    val eHi = numericalExponential(-twoX, step).upper
    val lo = divideLower((1.0 - eHi).nextDown().coerceAtLeast(0.0), (1.0 + eHi).nextUp()).coerceAtLeast(0.0)
    val hi = minOf(x, divideUpper((1.0 - eLo).nextUp(), (1.0 + eLo).nextDown().coerceAtLeast(1.0))).coerceAtMost(1.0)
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalTanhBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    val lo = numericalTanhPoint(box.lower, step).lower
    val hi = if (box.isPoint) numericalTanhPoint(box.lower, step).upper else numericalTanhPoint(box.upper, step).upper
    return RealBox(lo, hi)
}

internal fun numericalAsinhEndpoint(x: Double, upper: Boolean, step: () -> Unit): Double {
    step()
    if (!x.isFinite()) return x
    if (x == 0.0) return 0.0
    if (x < 0.0) return -numericalAsinhEndpoint(-x, !upper, step)
    val estimate = asinh(x)
    val dir = if (upper) 1.0 else -1.0
    var delta = maxOf(1.0, abs(estimate)) * 1e-12
    repeat(8) {
        val cand = (estimate + dir * delta).coerceAtLeast(0.0)
        val img = numericalSinhPoint(cand, step)
        val ok = if (upper) img.lower >= x else img.upper <= x
        if (ok) return cand
        delta *= 16.0
    }
    return if (upper) Double.POSITIVE_INFINITY else 0.0
}

internal fun numericalAsinhBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    val lo = numericalAsinhEndpoint(box.lower, upper = false, step)
    val hi = numericalAsinhEndpoint(box.upper, upper = true, step)
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalAcoshEndpoint(x: Double, upper: Boolean, step: () -> Unit): Double {
    step()
    if (x <= 1.0) return 0.0
    if (!x.isFinite()) return Double.POSITIVE_INFINITY
    val estimate = acosh(x)
    val dir = if (upper) 1.0 else -1.0
    var delta = maxOf(1.0, abs(estimate)) * 1e-12
    repeat(8) {
        val cand = (estimate + dir * delta).coerceAtLeast(0.0)
        val img = numericalCoshPoint(cand, step)
        val ok = if (upper) img.lower >= x else img.upper <= x
        if (ok) return cand
        delta *= 16.0
    }
    return if (upper) Double.POSITIVE_INFINITY else 0.0
}

internal fun numericalAcoshBox(box: RealBox, step: () -> Unit): RealBox {
    val valid = box.intersect(RealBox(1.0, Double.POSITIVE_INFINITY))
    if (valid.isEmpty) return RealBox.EMPTY
    val lo = numericalAcoshEndpoint(valid.lower, upper = false, step)
    val hi = numericalAcoshEndpoint(valid.upper, upper = true, step)
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalAtanhEndpoint(x: Double, upper: Boolean, step: () -> Unit): Double {
    step()
    if (x == 0.0) return 0.0
    if (x <= -1.0) return Double.NEGATIVE_INFINITY
    if (x >= 1.0) return Double.POSITIVE_INFINITY
    if (x < 0.0) return -numericalAtanhEndpoint(-x, !upper, step)
    val estimate = atanh(x)
    val dir = if (upper) 1.0 else -1.0
    var delta = maxOf(1.0, abs(estimate)) * 1e-12
    repeat(8) {
        val cand = (estimate + dir * delta).coerceAtLeast(0.0)
        val img = numericalTanhPoint(cand, step)
        val ok = if (upper) img.lower >= x else img.upper <= x
        if (ok) return cand
        delta *= 16.0
    }
    return if (upper) Double.POSITIVE_INFINITY else 0.0
}

internal fun numericalAtanhBox(box: RealBox, step: () -> Unit): RealBox {
    if (box.isEmpty || box.upper <= -1.0 || box.lower >= 1.0) return RealBox.EMPTY
    val lo = if (box.lower <= -1.0) Double.NEGATIVE_INFINITY else numericalAtanhEndpoint(box.lower, upper = false, step)
    val hi = if (box.upper >= 1.0) Double.POSITIVE_INFINITY else numericalAtanhEndpoint(box.upper, upper = true, step)
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalIntPowerPoint(x: Double, exponent: Int, step: () -> Unit): RealBox {
    step()
    if (exponent == 0) return RealBox.ONE
    if (exponent == 1) return RealBox.point(x)
    if (exponent < 0) {
        if (x == 0.0) return RealBox.EMPTY
        val pos = if (exponent == Int.MIN_VALUE) {
            numericalIntPowerPoint(x, Int.MAX_VALUE, step).timesOutward(RealBox.point(x))
        } else {
            numericalIntPowerPoint(x, -exponent, step)
        }
        return numericalReciprocalBox(pos)
    }
    var result = RealBox.ONE
    var base = RealBox.point(x)
    var rem = exponent
    while (rem > 0) {
        step()
        if ((rem and 1) != 0) result = result.timesOutward(base)
        rem = rem ushr 1
        if (rem > 0) base = base.squareOutward()
    }
    return result
}

internal fun numericalIntPowerBox(box: RealBox, exponent: Int, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    if (exponent == 0) return RealBox.ONE
    if (exponent == 1) return box
    if (exponent == 2) return box.squareOutward()
    if (exponent < 0) {
        val pos = if (exponent == Int.MIN_VALUE) {
            numericalIntPowerBox(box, Int.MAX_VALUE, step).timesOutward(box)
        } else {
            numericalIntPowerBox(box, -exponent, step)
        }
        return numericalReciprocalBox(pos)
    }
    val even = (exponent and 1) == 0
    return if (even) {
        val near = when {
            box.lower > 0.0 -> box.lower
            box.upper < 0.0 -> -box.upper
            else -> 0.0
        }
        val far = maxOf(abs(box.lower), abs(box.upper))
        val lo = if (near ==
            0.0) 0.0 else if (near.isFinite()) numericalIntPowerPoint(near, exponent, step).lower.coerceAtLeast(0.0)
        else Double.POSITIVE_INFINITY
        val hi = if (far.isFinite()) numericalIntPowerPoint(far, exponent, step).upper else Double.POSITIVE_INFINITY
        RealBox(lo, hi)
    } else {
        val lo = if (box.lower.isFinite()) {
            numericalIntPowerPoint(box.lower, exponent, step).lower
        } else {
            Double.NEGATIVE_INFINITY
        }
        val hi = if (box.upper.isFinite()) {
            numericalIntPowerPoint(box.upper, exponent, step).upper
        } else {
            Double.POSITIVE_INFINITY
        }
        RealBox(lo, hi)
    }
}

internal fun numericalPositiveNthRoot(value: Double, n: Int, upper: Boolean, step: () -> Unit): Double {
    step()
    require(n >= 1)
    if (value <= 0.0) return 0.0
    if (value == 1.0 || n == 1) return value
    if (!value.isFinite()) return Double.POSITIVE_INFINITY
    if (n ==
        2) return if (upper) kotlin.math.sqrt(value).nextUp() else kotlin.math.sqrt(value).nextDown().coerceAtLeast(0.0)
    val estimate = value.pow(1.0 / n.toDouble())
    if (!estimate.isFinite()) return if (upper) Double.POSITIVE_INFINITY else 0.0
    val dir = if (upper) 1.0 else -1.0
    var delta = maxOf(1e-15, abs(estimate) * 1e-13)
    repeat(10) {
        val cand = (estimate + dir * delta).coerceAtLeast(0.0)
        val img = numericalIntPowerPoint(cand, n, step)
        val ok = if (upper) img.lower >= value else img.upper <= value
        if (ok) return cand
        delta *= 16.0
    }
    return if (upper) Double.POSITIVE_INFINITY else 0.0
}

internal fun numericalRationalPowerBox(box: RealBox, exponent: BigFraction, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    if (exponent.isZero) return RealBox.ONE
    if (exponent.den == BIG_ONE) {
        val intExp = runCatching { exponent.num.toLongExact() }.getOrNull()
        if (intExp != null && intExp in Int.MIN_VALUE..Int.MAX_VALUE) {
            return numericalIntPowerBox(box, intExp.toInt(), step)
        }
    }
    if (exponent.num == BIG_ONE && exponent.den == com.eignex.util.numbers.BIG_TWO) {
        return box.sqrtOutward()
    }
    val positive = exponent.signum() > 0
    val valid = box.intersect(RealBox.NONNEGATIVE)
    if (valid.isEmpty || (!positive && valid.upper <= 0.0)) return RealBox.EMPTY
    val expBox = exponent.outwardRealBox()
    if (valid.isPoint && valid.lower == 0.0) return if (positive) RealBox.ZERO else RealBox.EMPTY
    val posPart = if (valid.lower > 0.0) {
        val logBox = numericalLogBox(valid, step)
        numericalExpBox(expBox.timesOutward(logBox), step)
    } else if (positive) {
        val hiLog = if (valid.upper.isFinite()) numericalLogarithmEndpoint(valid.upper, upper = true, step) else null
        val hi = if (hiLog !=
            null) numericalExpBox(expBox.timesOutward(RealBox(Double.NEGATIVE_INFINITY, hiLog)), step).upper
        else Double.POSITIVE_INFINITY
        RealBox(0.0, hi)
    } else {
        val hiLog = if (valid.upper.isFinite()) numericalLogarithmEndpoint(valid.upper, upper = true, step) else null
        val lo = if (hiLog !=
            null) numericalExpBox(expBox.timesOutward(RealBox(hiLog, hiLog)), step).lower.coerceAtLeast(0.0)
        else 0.0
        RealBox(lo, Double.POSITIVE_INFINITY)
    }
    return if (positive && valid.lower == 0.0) posPart.hull(RealBox.ZERO) else posPart
}

internal fun numericalSignedPowerPoint(x: Double, exponent: BigFraction, step: () -> Unit): RealBox {
    if (x == 0.0) return RealBox.ZERO
    if (!x.isFinite()) return RealBox(x, x)
    val mag = numericalRationalPowerBox(RealBox.point(abs(x)), exponent, step)
    return if (x < 0.0) mag.negate() else mag
}

internal fun numericalSignedPowerBox(box: RealBox, exponent: BigFraction, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    val lo = numericalSignedPowerPoint(box.lower, exponent, step).lower
    val hi = if (box.isPoint) numericalSignedPowerPoint(box.lower, exponent, step).upper
    else numericalSignedPowerPoint(box.upper, exponent, step).upper
    return RealBox(lo, maxOf(lo, hi))
}

internal fun numericalVariablePowerBox(base: RealBox, exponent: RealBox, step: () -> Unit): RealBox {
    if (base.isEmpty || exponent.isEmpty) return RealBox.EMPTY
    if (exponent.isPoint && exponent.lower == 0.0) return RealBox.ONE
    if (base.isPoint && base.lower == 1.0) return RealBox.ONE
    if (exponent.isPoint && exponent.lower.isFinite() && floor(exponent.lower) == exponent.lower &&
        exponent.lower in Int.MIN_VALUE.toDouble()..Int.MAX_VALUE.toDouble()
    ) {
        return numericalIntPowerBox(base, exponent.lower.toInt(), step)
    }
    var hull = RealBox.EMPTY
    val nonneg = base.intersect(RealBox.NONNEGATIVE)
    if (!nonneg.isEmpty) {
        hull = hull.hull(numericalNonnegVariablePowerBox(nonneg, exponent, step))
    }
    if (base.lower < 0.0) {
        val neg = base.intersect(RealBox(Double.NEGATIVE_INFINITY, 0.0))
        hull = hull.hull(numericalNegativeBaseVariablePowerBox(neg, exponent, step))
    }
    return hull
}

private fun numericalNonnegVariablePowerBox(nonneg: RealBox, exponent: RealBox, step: () -> Unit): RealBox {
    if (nonneg.isEmpty || exponent.isEmpty) return RealBox.EMPTY
    if (nonneg.isPoint && nonneg.lower == 0.0) {
        return when {
            exponent.upper < 0.0 -> RealBox.EMPTY
            exponent.lower > 0.0 -> RealBox.ZERO
            else -> RealBox(0.0, 1.0)
        }
    }
    if (nonneg.lower > 0.0) {
        val logBase = numericalLogBox(nonneg, step)
        return numericalExpBox(exponent.timesOutward(logBase), step)
    }
    // Base includes 0 and positive values.
    if (exponent.upper < 0.0) {
        val logHi = if (nonneg.upper.isFinite()) numericalLogarithmEndpoint(nonneg.upper, upper = true, step) else null
        val lo = if (logHi != null) {
            val prod = exponent.timesOutward(RealBox(Double.NEGATIVE_INFINITY, logHi))
            numericalExpBox(prod, step).lower.coerceAtLeast(0.0)
        } else 0.0
        return RealBox(lo, Double.POSITIVE_INFINITY)
    }
    val logHi = if (nonneg.upper.isFinite()) numericalLogarithmEndpoint(nonneg.upper, upper = true, step) else null
    val posImg = if (logHi != null) {
        numericalExpBox(exponent.timesOutward(RealBox(Double.NEGATIVE_INFINITY, logHi)), step)
    } else RealBox.NONNEGATIVE
    return posImg.hull(RealBox.ZERO)
}

private fun numericalNegativeBaseVariablePowerBox(neg: RealBox, exponent: RealBox, step: () -> Unit): RealBox {
    val absNeg = RealBox(if (neg.upper < 0.0) -neg.upper else 0.0, -neg.lower)
    if (!exponent.isBounded) {
        val mag = numericalNonnegVariablePowerBox(absNeg, exponent, step)
        return if (mag.isEmpty) RealBox.EMPTY else RealBox(-mag.upper, mag.upper)
    }
    val kLo = ceil(exponent.lower)
    val kHi = floor(exponent.upper)
    if (kLo > kHi) return RealBox.EMPTY
    if (kLo == kHi) {
        if (kLo in Int.MIN_VALUE.toDouble()..Int.MAX_VALUE.toDouble()) {
            return numericalIntPowerBox(neg, kLo.toInt(), step)
        }
        val mag = numericalNonnegVariablePowerBox(absNeg, RealBox.point(kLo), step)
        if (mag.isEmpty) return RealBox.EMPTY
        return when {
            abs(kLo) > 1e15 -> RealBox(-mag.upper, mag.upper)
            kLo % 2.0 == 0.0 -> mag
            else -> mag.negate()
        }
    }
    if (abs(kLo) > 1e15 || abs(kHi) > 1e15) {
        val mag = numericalNonnegVariablePowerBox(absNeg, RealBox(kLo, kHi), step)
        return if (mag.isEmpty) RealBox.EMPTY else RealBox(-mag.upper, mag.upper)
    }
    var out = RealBox.EMPTY
    val eLo = if (kLo % 2.0 == 0.0) kLo else kLo + 1.0
    val eHi = if (kHi % 2.0 == 0.0) kHi else kHi - 1.0
    if (eLo <= eHi) {
        val evenImg = if (eLo == eHi && eLo in Int.MIN_VALUE.toDouble()..Int.MAX_VALUE.toDouble()) {
            numericalIntPowerBox(neg, eLo.toInt(), step)
        } else {
            numericalNonnegVariablePowerBox(absNeg, RealBox(eLo, eHi), step)
        }
        out = out.hull(evenImg)
    }
    val oLo = if (kLo % 2.0 != 0.0) kLo else kLo + 1.0
    val oHi = if (kHi % 2.0 != 0.0) kHi else kHi - 1.0
    if (oLo <= oHi) {
        val oddImg = if (oLo == oHi && oLo in Int.MIN_VALUE.toDouble()..Int.MAX_VALUE.toDouble()) {
            numericalIntPowerBox(neg, oLo.toInt(), step)
        } else {
            numericalNonnegVariablePowerBox(absNeg, RealBox(oLo, oHi), step).negate()
        }
        out = out.hull(oddImg)
    }
    return out
}

internal fun numericalExpBaseBox(box: RealBox, base: BigFraction, step: () -> Unit): RealBox {
    if (box.isEmpty) return RealBox.EMPTY
    if (base == BigFraction.ONE) return RealBox.ONE
    val lnBase = numericalLogBox(base.outwardRealBox(), step)
    if (lnBase.isEmpty) return RealBox.EMPTY
    return numericalExpBox(box.timesOutward(lnBase), step)
}

internal fun numericalLogBaseBox(box: RealBox, base: BigFraction, step: () -> Unit): RealBox {
    if (box.isEmpty || box.upper <= 0.0) return RealBox.EMPTY
    val lnBase = numericalLogBox(base.outwardRealBox(), step)
    if (lnBase.isEmpty || 0.0 in lnBase) return RealBox.ENTIRE
    val lnX = numericalLogBox(box, step)
    if (lnX.isEmpty) return RealBox.EMPTY
    return numericalQuotientBox(lnX, lnBase)
}

/** Backward preimage of `sin(x) in image` (phase=0) or `cos(x) in image` (phase=1) intersected with [arg]. */
internal fun numericalWaveBackward(arg: RealBox, image: RealBox, phase: Int, step: () -> Unit): RealBox {
    val y = image.intersect(RealBox.UNIT)
    if (arg.isEmpty || y.isEmpty) return RealBox.EMPTY
    if (!arg.isBounded || (y.lower <= -1.0 && y.upper >= 1.0)) return arg
    // Only trim when the interval spans a modest number of half-periods so work stays bounded.
    val span = arg.upper - arg.lower
    if (!span.isFinite() || span > 64.0 || abs(arg.lower) > 1e12 || abs(arg.upper) > 1e12) return arg
    val inv = if (phase == 0) {
        circularImage(CircularFunction.ASIN, y.lower, y.upper, step)
    } else {
        circularImage(CircularFunction.ACOS, y.lower, y.upper, step)
    } ?: return RealBox.EMPTY
    val twoPiLo = piBox.lower * 2.0
    val twoPiHi = piBox.upper * 2.0
    val kMin = floor((arg.lower / if (arg.lower >= 0.0) twoPiHi else twoPiLo) - 2.0).toLong()
    val kMax = ceil((arg.upper / if (arg.upper >= 0.0) twoPiLo else twoPiHi) + 2.0).toLong()
    if (kMax - kMin > 32L) return arg
    var hull = RealBox.EMPTY
    val twoPi = RealBox(twoPiLo, twoPiHi)
    for (k in kMin..kMax) {
        step()
        val shift = twoPi.timesOutward(RealBox.point(k.toDouble()))
        if (phase == 0) {
            // Solutions: 2*k*pi + asin(y) and (2*k+1)*pi - asin(y)
            val b1 = shift.plusOutward(RealBox(inv.lo, inv.hi)).intersect(arg)
            val b2 = shift.plusOutward(piBox).minusOutward(RealBox(inv.lo, inv.hi)).intersect(arg)
            hull = hull.hull(b1).hull(b2)
        } else {
            // Solutions: 2*k*pi + acos(y) and 2*k*pi - acos(y)
            val b1 = shift.plusOutward(RealBox(inv.lo, inv.hi)).intersect(arg)
            val b2 = shift.minusOutward(RealBox(inv.lo, inv.hi)).intersect(arg)
            hull = hull.hull(b1).hull(b2)
        }
    }
    return hull
}

/** Backward preimage of `tan(x) in image` intersected with [arg]. */
internal fun numericalTanBackward(arg: RealBox, image: RealBox, step: () -> Unit): RealBox {
    if (arg.isEmpty || image.isEmpty) return RealBox.EMPTY
    if (!arg.isBounded) return arg
    val span = arg.upper - arg.lower
    if (!span.isFinite() || span > 64.0 || abs(arg.lower) > 1e12 || abs(arg.upper) > 1e12) return arg
    val inv = circularImage(CircularFunction.ATAN, image.lower, image.upper, step) ?: return arg
    val kMin = floor((arg.lower / if (arg.lower >= 0.0) piBox.upper else piBox.lower) - 2.0).toLong()
    val kMax = ceil((arg.upper / if (arg.upper >= 0.0) piBox.lower else piBox.upper) + 2.0).toLong()
    if (kMax - kMin > 32L) return arg
    var hull = RealBox.EMPTY
    for (k in kMin..kMax) {
        step()
        val shift = piBox.timesOutward(RealBox.point(k.toDouble()))
        val branch = shift.plusOutward(RealBox(inv.lo, inv.hi)).intersect(arg)
        hull = hull.hull(branch)
    }
    return hull
}
