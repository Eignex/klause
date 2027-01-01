package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.outwardAddLower
import com.eignex.klause.util.outwardAddUpper
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
enum class KleeneTruth { TRUE, FALSE, INDETERMINATE, UNDEFINED }

internal fun kleeneOr(a: KleeneTruth, b: KleeneTruth): KleeneTruth = when {
    a == KleeneTruth.UNDEFINED || b == KleeneTruth.UNDEFINED -> KleeneTruth.UNDEFINED
    a == KleeneTruth.TRUE || b == KleeneTruth.TRUE -> KleeneTruth.TRUE
    a == KleeneTruth.INDETERMINATE || b == KleeneTruth.INDETERMINATE -> KleeneTruth.INDETERMINATE
    else -> KleeneTruth.FALSE
}

internal fun kleeneAnd(a: KleeneTruth, b: KleeneTruth): KleeneTruth = when {
    a == KleeneTruth.UNDEFINED || b == KleeneTruth.UNDEFINED -> KleeneTruth.UNDEFINED
    a == KleeneTruth.FALSE || b == KleeneTruth.FALSE -> KleeneTruth.FALSE
    a == KleeneTruth.INDETERMINATE || b == KleeneTruth.INDETERMINATE -> KleeneTruth.INDETERMINATE
    else -> KleeneTruth.TRUE
}

@InternalKlauseApi
fun kleeneNot(a: KleeneTruth): KleeneTruth = when (a) {
    KleeneTruth.TRUE -> KleeneTruth.FALSE
    KleeneTruth.FALSE -> KleeneTruth.TRUE
    else -> a
}

@InternalKlauseApi
fun truthOfEnclosed(v: EnclosedValue): KleeneTruth = when {
    v.exact != null -> if (v.exact.isZero) KleeneTruth.FALSE else KleeneTruth.TRUE
    v.box.lower > 0.0 || v.box.upper < 0.0 -> KleeneTruth.TRUE
    v.box.isPoint && v.box.lower == 0.0 -> KleeneTruth.FALSE
    else -> KleeneTruth.INDETERMINATE
}

@InternalKlauseApi
fun compareEnclosedLe(a: EnclosedValue, b: EnclosedValue, tol: Double = 0.0): KleeneTruth {
    if (a.exact != null && b.exact != null) {
        val tf = BigFraction.ofDouble(tol) ?: BigFraction.ZERO
        return if (a.exact <= b.exact + tf) KleeneTruth.TRUE else KleeneTruth.FALSE
    }
    return when {
        a.box.upper <= outwardAddLower(b.box.lower, tol) -> KleeneTruth.TRUE
        a.box.lower > outwardAddUpper(b.box.upper, tol) -> KleeneTruth.FALSE
        else -> KleeneTruth.INDETERMINATE
    }
}

@InternalKlauseApi
fun compareEnclosedEq(a: EnclosedValue, b: EnclosedValue): KleeneTruth = when {
    a.exact != null && b.exact != null -> if (a.exact == b.exact) KleeneTruth.TRUE else KleeneTruth.FALSE
    a.box.isPoint && b.box.isPoint && a.box.lower == b.box.lower -> KleeneTruth.TRUE
    a.box.upper < b.box.lower || a.box.lower > b.box.upper -> KleeneTruth.FALSE
    else -> KleeneTruth.INDETERMINATE
}

@InternalKlauseApi
fun compareEnclosedNe(a: EnclosedValue, b: EnclosedValue): KleeneTruth = kleeneNot(compareEnclosedEq(a, b))

// Kleene complementarity check over a bounded coordinate and enclosed body activity.
@InternalKlauseApi
fun checkKleeneComplementarity(
    point: BigFraction,
    lower: BigFraction?,
    upper: BigFraction?,
    activity: EnclosedValue,
    tolerance: RationalTolerance,
    absTol: Double,
): KleeneTruth {
    val actNonneg = compareEnclosedLe(EnclosedValue.ZERO, activity, absTol)
    val actNonpos = compareEnclosedLe(activity, EnclosedValue.ZERO, absTol)
    val atEnd = kleeneOr(
        if (tolerance.atBound(point, lower)) actNonneg else KleeneTruth.FALSE,
        if (tolerance.atBound(point, upper)) actNonpos else KleeneTruth.FALSE,
    )
    return kleeneOr(atEnd, kleeneAnd(actNonneg, actNonpos))
}

@InternalKlauseApi
@Suppress("CyclomaticComplexMethod", "ReturnCount")
fun checkEnclosedAllDifferent(vals: MutableList<EnclosedValue>, checkpoint: (Long) -> Unit): KleeneTruth {
    if (vals.size < 2) return KleeneTruth.TRUE
    val exactSeen = HashSet<BigFraction>(vals.size)
    var allExact = true
    for (v in vals) {
        checkpoint(1L)
        val ex = v.exact
        if (ex != null) {
            if (!exactSeen.add(ex)) return KleeneTruth.FALSE
        } else allExact = false
    }
    if (allExact) return KleeneTruth.TRUE
    val inexactPoints = HashSet<Double>()
    val exactPoints = HashSet<Double>()
    for (v in vals) {
        checkpoint(1L)
        if (!v.box.isPoint) continue
        val value = if (v.box.lower == 0.0) 0.0 else v.box.lower
        if (v.exact == null) {
            if (value in exactPoints || !inexactPoints.add(value)) return KleeneTruth.FALSE
        } else {
            if (value in inexactPoints) return KleeneTruth.FALSE
            exactPoints.add(value)
        }
    }
    vals.sortWith { a, b ->
        (if (a.box.lower == 0.0) 0.0 else a.box.lower).compareTo(if (b.box.lower == 0.0) 0.0 else b.box.lower)
    }
    var hasAny = false
    var hasInexact = false
    var maxUpperAny = Double.NEGATIVE_INFINITY
    var maxUpperInexact = Double.NEGATIVE_INFINITY
    for (v in vals) {
        checkpoint(1L)
        if (v.exact == null) {
            if (hasAny && maxUpperAny >= v.box.lower) return KleeneTruth.INDETERMINATE
            if (!hasInexact || v.box.upper > maxUpperInexact) {
                maxUpperInexact = v.box.upper
                hasInexact = true
            }
        } else if (hasInexact && maxUpperInexact >= v.box.lower) {
            return KleeneTruth.INDETERMINATE
        }
        if (!hasAny || v.box.upper > maxUpperAny) {
            maxUpperAny = v.box.upper
            hasAny = true
        }
    }
    return KleeneTruth.TRUE
}
