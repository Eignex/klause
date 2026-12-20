package com.eignex.klause.arithmetic.nonlinear

import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

internal fun addFiniteCut(out: MutableList<NumericalLinearCut>, cut: NumericalLinearCut?) {
    if (cut != null && cut.isFinite()) out += cut
}

internal fun unaryLowerCut(slope: Double, intercept: Double): NumericalLinearCut? {
    // y >= slope * x + intercept  <=>  slope * x - y <= -intercept
    if (!slope.isFinite() || !intercept.isFinite()) return null
    val rhs = -intercept
    if (!rhs.isFinite()) return null
    return NumericalLinearCut(intArrayOf(0), doubleArrayOf(slope), -1.0, rhs)
}

internal fun unaryUpperCut(slope: Double, intercept: Double): NumericalLinearCut? {
    // y <= slope * x + intercept  <=>  -slope * x + y <= intercept
    if (!slope.isFinite() || !intercept.isFinite()) return null
    return NumericalLinearCut(intArrayOf(0), doubleArrayOf(-slope), 1.0, intercept)
}

internal fun convexSecantUpper(
    lo: Double,
    hi: Double,
    fLoUpper: Double,
    fHiUpper: Double,
): NumericalLinearCut? {
    if (!lo.isFinite() || !hi.isFinite() || lo >= hi) return null
    if (!fLoUpper.isFinite() || !fHiUpper.isFinite()) return null
    val slope = (fHiUpper - fLoUpper) / (hi - lo)
    if (!slope.isFinite()) return null
    // g(x) = f(x) - slope*x is convex on [lo, hi], so max_x g(x) = max(g(lo), g(hi)) for any rounded slope.
    val atLo = (fLoUpper - productLower(slope, lo)).nextUp()
    val atHi = (fHiUpper - productLower(slope, hi)).nextUp()
    val intercept = maxOf(atLo, atHi)
    return unaryUpperCut(slope, intercept)
}

internal fun concaveSecantLower(
    lo: Double,
    hi: Double,
    fLoLower: Double,
    fHiLower: Double,
): NumericalLinearCut? {
    if (!lo.isFinite() || !hi.isFinite() || lo >= hi) return null
    if (!fLoLower.isFinite() || !fHiLower.isFinite()) return null
    val slope = (fHiLower - fLoLower) / (hi - lo)
    if (!slope.isFinite()) return null
    // g(x) = f(x) - slope*x is concave on [lo, hi], so min_x g(x) = min(g(lo), g(hi)) for any rounded slope.
    val atLo = (fLoLower - productUpper(slope, lo)).nextDown()
    val atHi = (fHiLower - productUpper(slope, hi)).nextDown()
    val intercept = minOf(atLo, atHi)
    return unaryLowerCut(slope, intercept)
}

internal fun convexTangentLower(
    box: RealBox,
    at: Double,
    fAt: RealBox,
    derivAt: RealBox,
): NumericalLinearCut? {
    if (!at.isFinite() || !fAt.lower.isFinite() || !derivAt.isBounded) return null
    val slope = 0.5 * derivAt.lower + 0.5 * derivAt.upper
    if (!slope.isFinite()) return null
    val rawErr = maxOf(slope - derivAt.lower, derivAt.upper - slope)
    val dErr = if (rawErr == 0.0) 0.0 else rawErr.nextUp()
    val error = if (dErr == 0.0) {
        0.0
    } else if (box.isBounded) {
        val dist = maxOf((at - box.lower).nextUp(), (box.upper - at).nextUp()).coerceAtLeast(0.0)
        productUpper(dErr, dist)
    } else return null
    if (!error.isFinite()) return null
    val intercept = ((fAt.lower - productUpper(slope, at)).nextDown() - error).nextDown()
    return unaryLowerCut(slope, intercept)
}

internal fun concaveTangentUpper(
    box: RealBox,
    at: Double,
    fAt: RealBox,
    derivAt: RealBox,
): NumericalLinearCut? {
    if (!at.isFinite() || !fAt.upper.isFinite() || !derivAt.isBounded) return null
    val slope = 0.5 * derivAt.lower + 0.5 * derivAt.upper
    if (!slope.isFinite()) return null
    val rawErr = maxOf(slope - derivAt.lower, derivAt.upper - slope)
    val dErr = if (rawErr == 0.0) 0.0 else rawErr.nextUp()
    val error = if (dErr == 0.0) {
        0.0
    } else if (box.isBounded) {
        val dist = maxOf((at - box.lower).nextUp(), (box.upper - at).nextUp()).coerceAtLeast(0.0)
        productUpper(dErr, dist)
    } else return null
    if (!error.isFinite()) return null
    val intercept = ((fAt.upper - productLower(slope, at)).nextUp() + error).nextUp()
    return unaryUpperCut(slope, intercept)
}

internal fun convexNumericalEstimators(
    box: RealBox,
    anchor: Double?,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
): List<NumericalLinearCut> {
    if (box.isEmpty || box.isPoint) return emptyList()
    val cuts = ArrayList<NumericalLinearCut>(4)
    val fLo = if (box.lower.isFinite()) eval(box.lower) else null
    val fHi = if (box.upper.isFinite()) eval(box.upper) else null
    if (box.isBounded && fLo != null && fHi != null) {
        addFiniteCut(cuts, convexSecantUpper(box.lower, box.upper, fLo.upper, fHi.upper))
        val mid = 0.5 * box.lower + 0.5 * box.upper
        addFiniteCut(cuts, convexTangentLower(box, box.lower, fLo, deriv(box.lower)))
        addFiniteCut(cuts, convexTangentLower(box, box.upper, fHi, deriv(box.upper)))
        addFiniteCut(cuts, convexTangentLower(box, mid, eval(mid), deriv(mid)))
    } else {
        // Unbounded convex domain: still emit globally valid exact-derivative tangents (e.g. exp(x) >= 1 + x).
        if (fLo != null) addFiniteCut(cuts, convexTangentLower(box, box.lower, fLo, deriv(box.lower)))
        if (fHi != null) addFiniteCut(cuts, convexTangentLower(box, box.upper, fHi, deriv(box.upper)))
        if (0.0 in box && 0.0 != box.lower && 0.0 != box.upper) {
            addFiniteCut(cuts, convexTangentLower(box, 0.0, eval(0.0), deriv(0.0)))
        }
        if (1.0 in box && 1.0 != box.lower && 1.0 != box.upper) {
            addFiniteCut(cuts, convexTangentLower(box, 1.0, eval(1.0), deriv(1.0)))
        }
    }
    if (anchor != null && anchor.isFinite() && anchor in box) {
        addFiniteCut(cuts, convexTangentLower(box, anchor, eval(anchor), deriv(anchor)))
    }
    return cuts
}

internal fun concaveNumericalEstimators(
    box: RealBox,
    anchor: Double?,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
): List<NumericalLinearCut> {
    if (box.isEmpty || box.isPoint) return emptyList()
    val cuts = ArrayList<NumericalLinearCut>(4)
    val fLo = if (box.lower.isFinite()) eval(box.lower) else null
    val fHi = if (box.upper.isFinite()) eval(box.upper) else null
    if (box.isBounded && fLo != null && fHi != null) {
        addFiniteCut(cuts, concaveSecantLower(box.lower, box.upper, fLo.lower, fHi.lower))
        val mid = 0.5 * box.lower + 0.5 * box.upper
        addFiniteCut(cuts, concaveTangentUpper(box, box.lower, fLo, deriv(box.lower)))
        addFiniteCut(cuts, concaveTangentUpper(box, box.upper, fHi, deriv(box.upper)))
        addFiniteCut(cuts, concaveTangentUpper(box, mid, eval(mid), deriv(mid)))
    } else {
        if (fLo != null) addFiniteCut(cuts, concaveTangentUpper(box, box.lower, fLo, deriv(box.lower)))
        if (fHi != null) addFiniteCut(cuts, concaveTangentUpper(box, box.upper, fHi, deriv(box.upper)))
        if (0.0 in box && 0.0 != box.lower && 0.0 != box.upper) {
            addFiniteCut(cuts, concaveTangentUpper(box, 0.0, eval(0.0), deriv(0.0)))
        }
        if (1.0 in box && 1.0 != box.lower && 1.0 != box.upper) {
            addFiniteCut(cuts, concaveTangentUpper(box, 1.0, eval(1.0), deriv(1.0)))
        }
    }
    if (anchor != null && anchor.isFinite() && anchor in box) {
        addFiniteCut(cuts, concaveTangentUpper(box, anchor, eval(anchor), deriv(anchor)))
    }
    return cuts
}

/**
 * Linear under- and over-estimators for an S-curved function with inflection at [inflection]:
 * convex on `(-inf, inflection]` and concave on `[inflection, +inf)` when [convexBelowInflection] is true,
 * or concave on `(-inf, inflection]` and convex on `[inflection, +inf)` when false.
 */
internal fun sCurveNumericalEstimators(
    box: RealBox,
    anchor: Double?,
    convexBelowInflection: Boolean,
    inflection: Double = 0.0,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
): List<NumericalLinearCut> {
    if (box.isEmpty || box.isPoint) return emptyList()
    if (box.upper <= inflection) {
        return if (convexBelowInflection) convexNumericalEstimators(box, anchor, eval, deriv)
        else concaveNumericalEstimators(box, anchor, eval, deriv)
    }
    if (box.lower >= inflection) {
        return if (convexBelowInflection) concaveNumericalEstimators(box, anchor, eval, deriv)
        else convexNumericalEstimators(box, anchor, eval, deriv)
    }
    if (!box.isBounded) return emptyList()
    val cuts = ArrayList<NumericalLinearCut>(4)
    val lo = box.lower
    val hi = box.upper
    val fLo = eval(lo)
    val fHi = eval(hi)
    val fInf = eval(inflection)
    if (!fLo.isBounded || !fHi.isBounded || !fInf.isBounded) return cuts

    if (convexBelowInflection) {
        // Convex on [lo, inflection], concave on [inflection, hi].
        // Lower bound: find tangent point t in [lo, inflection] aiming at (hi, f(hi)).
        val tLow = findTangentPoint(lo, inflection, hi, fHi.lower, eval, deriv, upperAim = false)
        addSCurveLowerFromConvexLeft(cuts, lo, inflection, hi, tLow, fInf, fHi, eval, deriv)
        if (anchor != null && anchor in lo..inflection) {
            addSCurveLowerFromConvexLeft(cuts, lo, inflection, hi, anchor, fInf, fHi, eval, deriv)
        }
        // Upper bound: find tangent point t in [inflection, hi] aiming at (lo, f(lo)).
        val tHigh = findTangentPoint(inflection, hi, lo, fLo.upper, eval, deriv, upperAim = true)
        addSCurveUpperFromConcaveRight(cuts, lo, inflection, hi, tHigh, fLo, fInf, eval, deriv)
        if (anchor != null && anchor in inflection..hi) {
            addSCurveUpperFromConcaveRight(cuts, lo, inflection, hi, anchor, fLo, fInf, eval, deriv)
        }
    } else {
        // Concave on [lo, inflection], convex on [inflection, hi].
        // Mirror via g(x) = -f(x) which is convex on [lo, inflection] and concave on [inflection, hi].
        val negEval: (Double) -> RealBox = { x -> eval(x).negate() }
        val negDeriv: (Double) -> RealBox = { x -> deriv(x).negate() }
        val mirrored =
            sCurveNumericalEstimators(box, anchor, convexBelowInflection = true, inflection, negEval, negDeriv)
        for (c in mirrored) {
            // c: a*x + r*(-y) <= rhs  <=>  a*x + (-r)*y <= rhs
            addFiniteCut(cuts, NumericalLinearCut(c.argIndices, c.argCoeffs, -c.resultCoeff, c.rhs, c.strict))
        }
    }
    return cuts
}

private fun findTangentPoint(
    segLo: Double,
    segHi: Double,
    targetX: Double,
    targetY: Double,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
    upperAim: Boolean,
): Double {
    // Bisect for t in [segLo, segHi] where f(t) + f'(t)*(targetX - t) == targetY.
    var a = segLo
    var b = segHi
    repeat(16) {
        val m = 0.5 * a + 0.5 * b
        val fm = eval(m)
        val dm = deriv(m)
        if (!fm.isBounded || !dm.isBounded) return m
        val y = 0.5 * (fm.lower + fm.upper)
        val d = 0.5 * (dm.lower + dm.upper)
        val projected = y + d * (targetX - m)
        if (upperAim) {
            // Concave on [inflection, hi], targetX = lo < m: as m increases, projected increases.
            if (projected < targetY) a = m else b = m
        } else {
            // Convex on [lo, inflection], targetX = hi > m: as m increases, projected increases.
            if (projected > targetY) b = m else a = m
        }
    }
    return 0.5 * a + 0.5 * b
}

private fun addSCurveLowerFromConvexLeft(
    cuts: MutableList<NumericalLinearCut>,
    lo: Double,
    inflection: Double,
    hi: Double,
    at: Double,
    fInf: RealBox,
    fHi: RealBox,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
) {
    val fAt = eval(at)
    val dAt = deriv(at)
    if (!fAt.lower.isFinite() || !dAt.isBounded) return
    val slope = 0.5 * dAt.lower + 0.5 * dAt.upper
    if (!slope.isFinite()) return
    val dErr = maxOf(slope - dAt.lower, dAt.upper - slope).nextUp()
    val dist = maxOf((at - lo).nextUp(), (inflection - at).nextUp()).coerceAtLeast(0.0)
    val leftBound = ((fAt.lower - productUpper(slope, at)).nextDown() - productUpper(dErr, dist)).nextDown()
    // On [inflection, hi], f - slope*x is concave, so its minimum is at inflection or hi.
    val atInf = (fInf.lower - productUpper(slope, inflection)).nextDown()
    val atHi = (fHi.lower - productUpper(slope, hi)).nextDown()
    val intercept = minOf(leftBound, atInf, atHi)
    addFiniteCut(cuts, unaryLowerCut(slope, intercept))
}

private fun addSCurveUpperFromConcaveRight(
    cuts: MutableList<NumericalLinearCut>,
    lo: Double,
    inflection: Double,
    hi: Double,
    at: Double,
    fLo: RealBox,
    fInf: RealBox,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
) {
    val fAt = eval(at)
    val dAt = deriv(at)
    if (!fAt.upper.isFinite() || !dAt.isBounded) return
    val slope = 0.5 * dAt.lower + 0.5 * dAt.upper
    if (!slope.isFinite()) return
    val dErr = maxOf(slope - dAt.lower, dAt.upper - slope).nextUp()
    val dist = maxOf((at - inflection).nextUp(), (hi - at).nextUp()).coerceAtLeast(0.0)
    val rightBound = ((fAt.upper - productLower(slope, at)).nextUp() + productUpper(dErr, dist)).nextUp()
    // On [lo, inflection], f - slope*x is convex, so its maximum is at lo or inflection.
    val atLo = (fLo.upper - productLower(slope, lo)).nextUp()
    val atInf = (fInf.upper - productLower(slope, inflection)).nextUp()
    val intercept = maxOf(rightBound, atLo, atInf)
    addFiniteCut(cuts, unaryUpperCut(slope, intercept))
}

/** Outward mean-value affine strip using derivative enclosure [derivRange] over bounded [box]. */
internal fun mvtStripNumericalEstimators(
    box: RealBox,
    anchor: Double?,
    derivRange: RealBox,
    eval: (Double) -> RealBox,
): List<NumericalLinearCut> {
    if (!box.isBounded || box.isPoint || !derivRange.isBounded) return emptyList()
    val slope = 0.5 * derivRange.lower + 0.5 * derivRange.upper
    if (!slope.isFinite() || slope == 0.0) return emptyList()
    val at = anchor?.takeIf { it.isFinite() && it in box } ?: (0.5 * box.lower + 0.5 * box.upper)
    val fAt = eval(at)
    if (!fAt.isBounded) return emptyList()
    val dist = maxOf((at - box.lower).nextUp(), (box.upper - at).nextUp()).coerceAtLeast(0.0)
    val dErr = maxOf(abs(derivRange.lower - slope), abs(derivRange.upper - slope)).nextUp()
    val error = productUpper(dist, dErr)
    if (!error.isFinite()) return emptyList()
    val loInt = ((fAt.lower - productUpper(slope, at)).nextDown() - error).nextDown()
    val hiInt = ((fAt.upper - productLower(slope, at)).nextUp() + error).nextUp()
    val cuts = ArrayList<NumericalLinearCut>(2)
    addFiniteCut(cuts, unaryLowerCut(slope, loInt))
    addFiniteCut(cuts, unaryUpperCut(slope, hiInt))
    return cuts
}

internal fun productNumericalEstimators(left: RealBox, right: RealBox): List<NumericalLinearCut> {
    if (left.isEmpty || right.isEmpty) return emptyList()
    if (left.isPoint) {
        val c = left.lower
        return listOf(
            NumericalLinearCut(intArrayOf(1), doubleArrayOf(-c), 1.0, 0.0),
            NumericalLinearCut(intArrayOf(1), doubleArrayOf(c), -1.0, 0.0),
        )
    }
    if (right.isPoint) {
        val c = right.lower
        return listOf(
            NumericalLinearCut(intArrayOf(0), doubleArrayOf(-c), 1.0, 0.0),
            NumericalLinearCut(intArrayOf(0), doubleArrayOf(c), -1.0, 0.0),
        )
    }
    val cuts = ArrayList<NumericalLinearCut>(4)
    forEachMcCormickPlane(left.lower, left.upper, right.lower, right.upper) { a, b, upper ->
        if (!a.isFinite() || !b.isFinite()) return@forEachMcCormickPlane
        val sign = if (upper) -1.0 else 1.0
        val rhs = if (upper) (-productLower(a, b)).nextUp() else productUpper(a, b)
        addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0, 1), doubleArrayOf(sign * b, sign * a), -sign, rhs))
    }
    return cuts
}

internal fun quotientNumericalEstimators(num: RealBox, den: RealBox, img: RealBox): List<NumericalLinearCut> {
    if (num.isEmpty || den.isEmpty || img.isEmpty) return emptyList()
    if (den.isPoint && den.lower != 0.0) {
        val d = den.lower
        // num = d * y  <=>  num - d*y <= 0 and -num + d*y <= 0
        return listOf(
            NumericalLinearCut(intArrayOf(0), doubleArrayOf(1.0), -d, 0.0),
            NumericalLinearCut(intArrayOf(0), doubleArrayOf(-1.0), d, 0.0),
        )
    }
    // u = y * v => McCormick on (y in img, v in den) matching u (arg 0).
    val cuts = ArrayList<NumericalLinearCut>(4)
    forEachMcCormickPlane(img.lower, img.upper, den.lower, den.upper) { y0, v0, upper ->
        if (!y0.isFinite() || !v0.isFinite()) return@forEachMcCormickPlane
        val sign = if (upper) -1.0 else 1.0
        // lower: v0*y + y0*v - u <= y0*v0; upper: -v0*y - y0*v + u <= -y0*v0
        val rhs = if (upper) (-productLower(y0, v0)).nextUp() else productUpper(y0, v0)
        addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0, 1), doubleArrayOf(-sign, sign * y0), sign * v0, rhs))
    }
    return cuts
}

internal fun euclideanNormNumericalEstimators(
    args: List<RealBox>,
    anchor: DoubleArray?,
): List<NumericalLinearCut> {
    val n = args.size
    val cuts = ArrayList<NumericalLinearCut>(2 * n + 2)
    // Component lower bounds: y >= x_i and y >= -x_i
    for (i in 0 until n) {
        cuts += NumericalLinearCut(intArrayOf(i), doubleArrayOf(1.0), -1.0, 0.0)
        cuts += NumericalLinearCut(intArrayOf(i), doubleArrayOf(-1.0), -1.0, 0.0)
    }
    // Supporting hyperplane at anchor (or box center): sum (a_i / ||a||) * x_i <= y
    val pt = DoubleArray(n) { i ->
        val a = anchor?.getOrNull(i)
        when {
            a != null && a.isFinite() -> a
            args[i].isBounded -> 0.5 * args[i].lower + 0.5 * args[i].upper
            args[i].lower.isFinite() -> args[i].lower
            args[i].upper.isFinite() -> args[i].upper
            else -> 0.0
        }
    }
    var sumSqHi = 0.0
    for (v in pt) sumSqHi = outwardAddUpper(sumSqHi, productUpper(v, v))
    if (sumSqHi > 0.0 && sumSqHi.isFinite()) {
        val normHi = kotlin.math.sqrt(sumSqHi).nextUp()
        // For any vector g with ||g||_2 <= 1, Cauchy-Schwarz gives g . x <= ||x||_2 = y everywhere!
        val g = DoubleArray(n) { i ->
            val v = pt[i]
            if (v == 0.0) 0.0 else if (v > 0.0) divideLower(v, normHi) else divideUpper(v, normHi)
        }
        var gNormSqHi = 0.0
        for (gi in g) gNormSqHi = outwardAddUpper(gNormSqHi, productUpper(gi, gi))
        if (gNormSqHi <= 1.0) {
            val indices = IntArray(n) { it }
            addFiniteCut(cuts, NumericalLinearCut(indices, g, -1.0, 0.0))
        }
    }
    // Upper bound over bounded box: y <= sum_i max(|x_i|) is already in forward box, and for sign-definite
    // coordinates y <= sum_i s_i * x_i (triangle inequality: ||x||_2 <= ||x||_1).
    val signCoeffs = DoubleArray(n)
    var allSignDefinite = true
    for (i in 0 until n) {
        when {
            args[i].lower >= 0.0 -> signCoeffs[i] = -1.0
            args[i].upper <= 0.0 -> signCoeffs[i] = 1.0
            else -> allSignDefinite = false
        }
    }
    if (allSignDefinite) {
        cuts += NumericalLinearCut(IntArray(n) { it }, signCoeffs, 1.0, 0.0)
    }
    return cuts
}

internal inline fun <T> forEachMcCormickPlane(
    lo: T,
    hi: T,
    otherLo: T,
    otherHi: T,
    emit: (T, T, Boolean) -> Unit,
) {
    emit(lo, otherLo, false)
    emit(hi, otherHi, false)
    emit(hi, otherLo, true)
    emit(lo, otherHi, true)
}
