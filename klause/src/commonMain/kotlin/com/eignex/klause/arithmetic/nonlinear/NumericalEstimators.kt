package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.util.outwardAddLower
import com.eignex.klause.util.outwardAddUpper
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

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

// A cut on `-f(x)` read as a cut on `f(x)`.
private fun NumericalLinearCut.mirrored() = NumericalLinearCut(argIndices, argCoeffs, -resultCoeff, rhs, strict)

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
): NumericalLinearCut? = convexSecantUpper(lo, hi, -fLoLower, -fHiLower)?.mirrored()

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
): List<NumericalLinearCut> =
    convexNumericalEstimators(box, anchor, { eval(it).negate() }, { deriv(it).negate() }).map { it.mirrored() }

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
    val negEval: (Double) -> RealBox = { x -> eval(x).negate() }
    val negDeriv: (Double) -> RealBox = { x -> deriv(x).negate() }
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
        fun addLower(at: Double) =
            addFiniteCut(cuts, sCurveLower(lo, inflection, inflection, hi, at, fInf, fHi, eval, deriv))
        addLower(tLow)
        if (anchor != null && anchor in lo..inflection) addLower(anchor)
        // Upper bound: find tangent point t in [inflection, hi] aiming at (lo, f(lo)).
        val tHigh = findTangentPoint(inflection, hi, lo, fLo.upper, eval, deriv, upperAim = true)
        fun addUpper(at: Double) = addFiniteCut(
            cuts,
            sCurveLower(inflection, hi, inflection, lo, at, fInf.negate(), fLo.negate(), negEval, negDeriv)?.mirrored(),
        )
        addUpper(tHigh)
        if (anchor != null && anchor in inflection..hi) addUpper(anchor)
    } else {
        // Concave on [lo, inflection], convex on [inflection, hi].
        // Mirror via g(x) = -f(x), which is convex on [lo, inflection] and concave on [inflection, hi].
        val mirrored =
            sCurveNumericalEstimators(box, anchor, convexBelowInflection = true, inflection, negEval, negDeriv)
        for (cut in mirrored) addFiniteCut(cuts, cut.mirrored())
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

// The tangent at [at] on the convex segment [from, to], lowered until it also bounds the concave rest of the curve,
// which runs from the inflection to [far].
private fun sCurveLower(
    from: Double,
    to: Double,
    inflection: Double,
    far: Double,
    at: Double,
    fInf: RealBox,
    fFar: RealBox,
    eval: (Double) -> RealBox,
    deriv: (Double) -> RealBox,
): NumericalLinearCut? {
    val fAt = eval(at)
    val dAt = deriv(at)
    if (!fAt.lower.isFinite() || !dAt.isBounded) return null
    val slope = 0.5 * dAt.lower + 0.5 * dAt.upper
    if (!slope.isFinite()) return null
    val dErr = maxOf(slope - dAt.lower, dAt.upper - slope).nextUp()
    val dist = maxOf((at - from).nextUp(), (to - at).nextUp()).coerceAtLeast(0.0)
    val onSegment = ((fAt.lower - productUpper(slope, at)).nextDown() - productUpper(dErr, dist)).nextDown()
    // f - slope*x is concave on the rest, so its minimum is at one of its ends.
    val atInf = (fInf.lower - productUpper(slope, inflection)).nextDown()
    val atFar = (fFar.lower - productUpper(slope, far)).nextDown()
    return unaryLowerCut(slope, minOf(onSegment, atInf, atFar))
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

private fun scaledOperand(operand: Int, factor: Double): List<NumericalLinearCut> = listOf(
    NumericalLinearCut(intArrayOf(operand), doubleArrayOf(-factor), 1.0, 0.0),
    NumericalLinearCut(intArrayOf(operand), doubleArrayOf(factor), -1.0, 0.0),
)

internal fun productNumericalEstimators(left: RealBox, right: RealBox): List<NumericalLinearCut> {
    if (left.isEmpty || right.isEmpty) return emptyList()
    if (left.isPoint) return scaledOperand(1, left.lower)
    if (right.isPoint) return scaledOperand(0, right.lower)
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

// The plane through the origin along `anchor`, or along the box where no anchor is given. Cauchy-Schwarz puts
// `g . x <= ||x||` everywhere for any `||g|| <= 1`, so only the rounded length of `g` needs a check.
internal fun euclideanNormSupport(args: List<RealBox>, anchor: List<Double>?): NumericalLinearCut? {
    val at = DoubleArray(args.size) { i ->
        val value = anchor?.getOrNull(i)
        when {
            value != null && value.isFinite() -> value
            args[i].isBounded -> args[i].midpoint()
            args[i].lower.isFinite() -> args[i].lower
            args[i].upper.isFinite() -> args[i].upper
            else -> 0.0
        }
    }
    val lengthSquared = squaredLengthUpper(at)
    if (lengthSquared <= 0.0 || !lengthSquared.isFinite()) return null
    val length = sqrt(lengthSquared).nextUp()
    val direction = DoubleArray(at.size) { i ->
        val value = at[i]
        if (value == 0.0) 0.0 else if (value > 0.0) divideLower(value, length) else divideUpper(value, length)
    }
    if (squaredLengthUpper(direction) > 1.0) return null
    return NumericalLinearCut(IntArray(at.size) { it }, direction, -1.0, 0.0).takeIf { it.isFinite() }
}

private fun squaredLengthUpper(vector: DoubleArray): Double =
    vector.fold(0.0) { sum, value -> outwardAddUpper(sum, productUpper(value, value)) }

internal fun bivariateMvtEstimators(
    x0Box: RealBox,
    x1Box: RealBox,
    a0: Double,
    a1: Double,
    fAt: RealBox,
    g0Box: RealBox,
    g1Box: RealBox,
): List<NumericalLinearCut> {
    if (!fAt.isBounded || !g0Box.isBounded || !g1Box.isBounded) return emptyList()
    val m0 = g0Box.midpoint()
    val m1 = g1Box.midpoint()
    if (!m0.isFinite() || !m1.isFinite()) return emptyList()
    val e0 = maxOf(abs(g0Box.lower - m0), abs(g0Box.upper - m0)).nextUp()
    val e1 = maxOf(abs(g1Box.lower - m1), abs(g1Box.upper - m1)).nextUp()
    val d0 = maxOf((a0 - x0Box.lower).nextUp(), (x0Box.upper - a0).nextUp()).coerceAtLeast(0.0)
    val d1 = maxOf((a1 - x1Box.lower).nextUp(), (x1Box.upper - a1).nextUp()).coerceAtLeast(0.0)
    val err = outwardAddUpper(productUpper(e0, d0), productUpper(e1, d1))
    if (!err.isFinite()) return emptyList()
    val linLo = outwardAddLower(productLower(m0, a0), productLower(m1, a1))
    val linHi = outwardAddUpper(productUpper(m0, a0), productUpper(m1, a1))
    val loInt = ((fAt.lower - linHi).nextDown() - err).nextDown()
    val hiInt = ((fAt.upper - linLo).nextUp() + err).nextUp()
    val cuts = ArrayList<NumericalLinearCut>(2)
    addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0, 1), doubleArrayOf(m0, m1), -1.0, -loInt))
    addFiniteCut(cuts, NumericalLinearCut(intArrayOf(0, 1), doubleArrayOf(-m0, -m1), 1.0, hiInt))
    return cuts
}
