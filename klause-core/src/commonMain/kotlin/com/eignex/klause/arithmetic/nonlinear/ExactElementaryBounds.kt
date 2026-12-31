package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.numbers.BigFraction

private val EXACT_DYADIC_SCALE = BigFraction.ofLong(EXACT_DYADIC_SCALE_DENOMINATOR)
private val TWO = BigFraction.ofLong(2L)

@InternalKlauseApi
fun BigFraction.fitsExactLp(): Boolean = maxBitLength() <= EXACT_LP_MAX_BITS

@InternalKlauseApi
fun ExactRationalArithmetic.roundOutward(value: BigFraction, upper: Boolean): BigFraction {
    val scaled = multiply(if (upper) value else value.negated(), EXACT_DYADIC_SCALE)
    val rounded = scaled.ceil()
    return divide(if (upper) rounded else rounded.negated(), EXACT_DYADIC_SCALE)
}

internal fun ExactRationalArithmetic.exactBoxAdd(a: ExactBox, b: ExactBox): ExactBox {
    if (a.isEmpty || b.isEmpty) return ExactBox.EMPTY
    val lo = if (a.lower != null && b.lower != null) add(a.lower, b.lower) else null
    val hi = if (a.upper != null && b.upper != null) add(a.upper, b.upper) else null
    return ExactBox(lo, hi)
}

// The products over two boxes. An open side is an infinite end, zero times an infinite end is zero, and a corner whose
// product [multiply] withholds counts as infinite.
@Suppress("CyclomaticComplexMethod")
internal inline fun boxProduct(
    a: ExactBox,
    b: ExactBox,
    multiply: (BigFraction, BigFraction) -> BigFraction?,
): ExactBox {
    if (a.isEmpty || b.isEmpty) return ExactBox.EMPTY
    var least: BigFraction? = null
    var greatest: BigFraction? = null
    var openBelow = false
    var openAbove = false
    for (corner in 0 until 4) {
        val leftUpper = (corner and 1) != 0
        val rightUpper = (corner and 2) != 0
        val left = if (leftUpper) a.upper else a.lower
        val right = if (rightUpper) b.upper else b.lower
        val sign = (left?.signum() ?: if (leftUpper) 1 else -1) * (right?.signum() ?: if (rightUpper) 1 else -1)
        val product = when {
            sign == 0 -> BigFraction.ZERO
            left == null || right == null -> null
            else -> multiply(left, right)
        }
        if (product != null) {
            if (least == null || product < least) least = product
            if (greatest == null || product > greatest) greatest = product
        } else if (sign > 0) {
            openAbove = true
        } else {
            openBelow = true
        }
    }
    return ExactBox(least.takeUnless { openBelow }, greatest.takeUnless { openAbove })
}

internal fun ExactRationalArithmetic.exactBoxMul(a: ExactBox, b: ExactBox): ExactBox =
    boxProduct(a, b) { left, right -> multiply(left, right) }

@InternalKlauseApi
fun ExactRationalArithmetic.exactQuotientBox(num: ExactBox, den: ExactBox): ExactBox {
    if (num.isEmpty || den.isEmpty || den.isZero) return ExactBox.EMPTY
    return if (num.isZero) ExactBox.ZERO else exactBoxMul(num, exactReciprocalBox(den))
}

internal fun ExactRationalArithmetic.exactBoxSquare(box: ExactBox): ExactBox {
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

internal fun ExactRationalArithmetic.exactReciprocalBox(box: ExactBox): ExactBox {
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

@InternalKlauseApi
fun ExactRationalArithmetic.exactSqrtPoint(
    value: BigFraction,
    terms: Int,
): RationalEnclosure = execution.operation {
    require(value.signum() >= 0) { "exactSqrt requires nonnegative input" }
    if (value.isZero || value == BigFraction.ONE) return@operation RationalEnclosure.point(value)
    // Scale value by 4^(-k) into [1/4, 4] for fast convergence.
    val bitDiff = value.numeratorBitLength() - value.denominatorBitLength()
    val halfShift = bitDiff / 2
    val scale = dyadicGrid(halfShift.toLong())
    val scaleSq = multiply(scale, scale)
    val reduced = divide(value, scaleSq)
    scaledRoot(reduced, scale, terms) { multiply(it, it) }
}

// Bisects for the root whose power `raise` computes is `reduced`, and encloses that root times `scale`. The scaling
// leaves a root below two, and halving from two reaches every bit of a dyadic root, so whole roots come out as points.
private inline fun ExactRationalArithmetic.scaledRoot(
    reduced: BigFraction,
    scale: BigFraction,
    terms: Int,
    raise: (BigFraction) -> BigFraction,
): RationalEnclosure {
    var lo = BigFraction.ZERO
    var hi = TWO
    repeat(2 * terms + 8) {
        val mid = divide(add(lo, hi), TWO)
        val raised = raise(mid)
        when {
            raised < reduced -> lo = mid
            raised > reduced -> hi = mid
            else -> return RationalEnclosure.point(multiply(mid, scale))
        }
    }
    return RationalEnclosure(multiply(lo, scale), multiply(hi, scale))
}

internal fun ExactRationalArithmetic.exactSqrtBox(box: ExactBox, terms: Int): ExactBox {
    val nonneg = box.intersect(ExactBox.NONNEGATIVE)
    if (nonneg.isEmpty) return ExactBox.EMPTY
    val lo = exactSqrtPoint(checkNotNull(nonneg.lower), terms).lower
    val hi = nonneg.upper?.let { exactSqrtPoint(it, terms).upper }
    return ExactBox(lo, hi)
}

internal fun ExactRationalArithmetic.exactPositiveNthRootPoint(
    value: BigFraction,
    n: Int,
    terms: Int,
): RationalEnclosure = execution.operation {
    require(n >= 1 && value.signum() >= 0)
    if (value.isZero || value == BigFraction.ONE || n == 1) return@operation RationalEnclosure.point(value)
    if (n == 2) return@operation exactSqrtPoint(value, terms)
    val bitDiff = value.numeratorBitLength() - value.denominatorBitLength()
    val shift = bitDiff / n
    val scale = dyadicGrid(shift.toLong())
    val scalePow = power(RationalEnclosure.point(scale), n).lower
    val reduced = divide(value, scalePow)
    scaledRoot(reduced, scale, terms) { power(RationalEnclosure.point(it), n).lower }
}

internal fun BigFraction.toIntExactOrNull(): Int? =
    toLongExactOrNull()?.takeIf { it in Int.MIN_VALUE..Int.MAX_VALUE }?.toInt()

@InternalKlauseApi
fun ExactRationalArithmetic.exactBoundedLine(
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
    } catch (_: ArithmeticResourceLimit) {
        null
    }
    return rounded ?: build(slope, intercept)
}

// The secant lies above a convex f and below a concave one: f(x) - s*x takes that extreme at an endpoint.
internal fun ExactRationalArithmetic.exactSecant(
    domain: RationalEnclosure,
    convex: Boolean,
    eval: (BigFraction) -> RationalEnclosure?,
): ExactLinearCut? {
    val atLower = eval(domain.lower) ?: return null
    val atUpper = eval(domain.upper) ?: return null
    val fLo = if (convex) atLower.upper else atLower.lower
    val fHi = if (convex) atUpper.upper else atUpper.lower
    val slope = divide(add(fHi, fLo.negated()), add(domain.upper, domain.lower.negated()))
    val intLo = add(fLo, multiply(slope, domain.lower).negated())
    val intHi = add(fHi, multiply(slope, domain.upper).negated())
    return exactBoundedLine(domain, slope, if (convex == (intLo >= intHi)) intLo else intHi, upper = convex)
}

// `eval` and `deriv` are null where the function or its slope is unbounded, which drops the cuts that need them.
internal fun ExactRationalArithmetic.exactCurvedEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    convex: Boolean,
    eval: (BigFraction) -> RationalEnclosure?,
    deriv: (BigFraction) -> RationalEnclosure?,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    val cuts = ArrayList<ExactLinearCut>(4)
    exactSecant(domain, convex, eval)?.let(cuts::add)

    fun addTangent(at: BigFraction) {
        val fAt = eval(at) ?: return
        val dAt = deriv(at) ?: return
        val m = dAt.lower
        val dErr = add(dAt.upper, m.negated())
        // The slope dAt.lower errs to the safe side of f'(at) on one side of `at`. Over the distance to the far
        // endpoint on the other side, the error is at most dErr times that distance.
        val distance = if (convex) add(at, domain.lower.negated()) else add(domain.upper, at.negated())
        val baseInt = add(if (convex) fAt.lower else fAt.upper, multiply(m, at).negated())
        val error = multiply(dErr, distance)
        val adjInt = add(baseInt, if (convex) error.negated() else error)
        exactBoundedLine(domain, m, adjInt, upper = !convex)?.let(cuts::add)
    }

    val mid = divide(add(domain.lower, domain.upper), TWO)
    addTangent(mid)
    if (anchor != null && domain.contains(anchor) && anchor != mid) addTangent(anchor)
    return cuts
}

internal fun ExactRationalArithmetic.exactSCurveEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    convexBelowZero: Boolean,
    eval: (BigFraction) -> RationalEnclosure?,
    deriv: (BigFraction) -> RationalEnclosure?,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    if (domain.upper <= BigFraction.ZERO) return exactCurvedEstimators(box, anchor, convexBelowZero, eval, deriv)
    if (domain.lower >= BigFraction.ZERO) return exactCurvedEstimators(box, anchor, !convexBelowZero, eval, deriv)
    val convexEnd = if (convexBelowZero) domain.lower else domain.upper
    val concaveEnd = if (convexBelowZero) domain.upper else domain.lower
    val below = exactSCurveLower(domain, convexEnd, concaveEnd, eval, deriv)
    val above = exactSCurveLower(
        domain, concaveEnd, convexEnd,
        eval = { at -> eval(at)?.let { negate(it) } },
        deriv = { at -> deriv(at)?.let { negate(it) } },
    )
    return listOfNotNull(
        below,
        above?.let { ExactLinearCut(it.argIndices, it.argCoeffs, it.resultCoeff.negated(), it.rhs, it.strict) },
    )
}

// Bounds from below a function that is convex between zero and `convexEnd` and concave between zero and `concaveEnd`:
// the tangent halfway along the convex part, lowered until it also lies below both ends of the concave part.
private fun ExactRationalArithmetic.exactSCurveLower(
    domain: RationalEnclosure,
    convexEnd: BigFraction,
    concaveEnd: BigFraction,
    eval: (BigFraction) -> RationalEnclosure?,
    deriv: (BigFraction) -> RationalEnclosure?,
): ExactLinearCut? {
    val at = divide(convexEnd, TWO)
    val value = eval(at) ?: return null
    val slopes = deriv(at) ?: return null
    val atZero = eval(BigFraction.ZERO) ?: return null
    val atEnd = eval(concaveEnd) ?: return null
    // The slope errs by at most the width of its enclosure, over at most half of the convex part.
    val distance = at.abs()
    val error = multiply(add(slopes.upper, slopes.lower.negated()), distance)
    val onConvex = add(add(value.lower, multiply(slopes.lower, at).negated()), error.negated())
    val onEnd = add(atEnd.lower, multiply(slopes.lower, concaveEnd).negated())
    val onEnds = if (atZero.lower <= onEnd) atZero.lower else onEnd
    return exactBoundedLine(domain, slopes.lower, if (onConvex <= onEnds) onConvex else onEnds, upper = false)
}

@InternalKlauseApi
fun ExactRationalArithmetic.anchorOrMidpoint(domain: RationalEnclosure, anchor: BigFraction?): BigFraction =
    anchor?.takeIf { domain.contains(it) } ?: divide(add(domain.lower, domain.upper), TWO)

internal fun ExactRationalArithmetic.farthestDistance(domain: RationalEnclosure, at: BigFraction): BigFraction {
    val left = add(at, domain.lower.negated())
    val right = add(domain.upper, at.negated())
    return if (left >= right) left else right
}

internal fun ExactRationalArithmetic.exactMvtStripEstimators(
    box: ExactBox,
    anchor: BigFraction?,
    derivRange: RationalEnclosure,
    eval: (BigFraction) -> RationalEnclosure?,
): List<ExactLinearCut> {
    val domain = box.toEnclosure() ?: return emptyList()
    if (domain.isPoint) return emptyList()
    val at = anchorOrMidpoint(domain, anchor)
    val fAt = eval(at) ?: return emptyList()
    val slope = divide(add(derivRange.lower, derivRange.upper), TWO)
    val dErr = add(derivRange.upper, slope.negated())
    val err = multiply(dErr, farthestDistance(domain, at))
    val baseLo = add(add(fAt.lower, multiply(slope, at).negated()), err.negated())
    val baseHi = add(add(fAt.upper, multiply(slope, at).negated()), err)
    val cuts = ArrayList<ExactLinearCut>(2)
    exactBoundedLine(domain, slope, baseLo, upper = false)?.let(cuts::add)
    exactBoundedLine(domain, slope, baseHi, upper = true)?.let(cuts::add)
    return cuts
}

private fun exactScaledOperand(operand: Int, factor: BigFraction): List<ExactLinearCut> =
    if (!factor.fitsExactLp()) emptyList()
    else listOf(
        ExactLinearCut(intArrayOf(operand), listOf(factor.negated()), BigFraction.ONE, BigFraction.ZERO),
        ExactLinearCut(intArrayOf(operand), listOf(factor), BigFraction.MINUS_ONE, BigFraction.ZERO),
    )

internal fun ExactRationalArithmetic.exactProductEstimators(left: ExactBox, right: ExactBox): List<ExactLinearCut> {
    if (left.isEmpty || right.isEmpty) return emptyList()
    if (left.isPoint) return exactScaledOperand(1, checkNotNull(left.lower))
    if (right.isPoint) return exactScaledOperand(0, checkNotNull(right.lower))
    val lLo = left.lower
    val lHi = left.upper
    val rLo = right.lower
    val rHi = right.upper
    val cuts = ArrayList<ExactLinearCut>(4)
    fun addPlane(a: BigFraction, b: BigFraction, upper: Boolean) {
        val prod = multiply(a, b)
        if (!a.fitsExactLp() || !b.fitsExactLp() || !prod.fitsExactLp()) return
        cuts += if (upper) {
            ExactLinearCut(intArrayOf(0, 1), listOf(b.negated(), a.negated()), BigFraction.ONE, prod.negated())
        } else {
            ExactLinearCut(intArrayOf(0, 1), listOf(b, a), BigFraction.MINUS_ONE, prod)
        }
    }
    // Each McCormick plane relies only on its two participating endpoint bounds, so half-bounded
    // operands still contribute sound linear envelopes.
    if (lLo != null && rLo != null) addPlane(lLo, rLo, upper = false)
    if (lHi != null && rHi != null) addPlane(lHi, rHi, upper = false)
    if (lHi != null && rLo != null) addPlane(lHi, rLo, upper = true)
    if (lLo != null && rHi != null) addPlane(lLo, rHi, upper = true)
    return cuts
}

internal fun ExactRationalArithmetic.exactQuotientEstimators(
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

internal fun ExactRationalArithmetic.exactBivariateMvtEstimators(
    x0: RationalEnclosure,
    x1: RationalEnclosure,
    a0: BigFraction,
    a1: BigFraction,
    fAt: RationalEnclosure,
    slopes0: RationalEnclosure,
    slopes1: RationalEnclosure,
): List<ExactLinearCut> {
    val m0 = roundOutward(divide(add(slopes0.lower, slopes0.upper), TWO), upper = false)
    val m1 = roundOutward(divide(add(slopes1.lower, slopes1.upper), TWO), upper = false)
    if (!m0.fitsExactLp() || !m1.fitsExactLp()) return emptyList()
    val err = add(
        multiply(farthestDistance(slopes0, m0), farthestDistance(x0, a0)),
        multiply(farthestDistance(slopes1, m1), farthestDistance(x1, a1)),
    )
    val lin = add(multiply(m0, a0), multiply(m1, a1))
    val lower = roundOutward(add(add(fAt.lower, lin.negated()), err.negated()), upper = false)
    val upper = roundOutward(add(add(fAt.upper, lin.negated()), err), upper = true)
    val cuts = ArrayList<ExactLinearCut>(2)
    if (lower.fitsExactLp()) {
        cuts += ExactLinearCut(intArrayOf(0, 1), listOf(m0, m1), BigFraction.MINUS_ONE, lower.negated())
    }
    if (upper.fitsExactLp()) {
        cuts += ExactLinearCut(intArrayOf(0, 1), listOf(m0.negated(), m1.negated()), BigFraction.ONE, upper)
    }
    return cuts
}
