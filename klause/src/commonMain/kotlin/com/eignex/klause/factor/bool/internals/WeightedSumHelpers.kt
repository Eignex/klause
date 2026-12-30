package com.eignex.klause.factor.bool.internals

import com.eignex.klause.factor.CoeffLookup
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.ceilDivLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntLongMap
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap

internal fun linearDegree(sum: Long, op: LinearOp, bound: Long, softCap: Int): Int {
    val d = sum - bound
    return when (op) {
        LinearOp.LE -> if (d <= 0L) 0 else compressViolation(d, softCap)
        LinearOp.GE -> if (d >= 0L) 0 else compressViolation(-d, softCap)
        LinearOp.EQ -> if (d == 0L) 0 else compressViolation(if (d < 0L) -d else d, softCap)
        LinearOp.NE -> if (d != 0L) 0 else 1
    }
}

internal fun rangeDistance(sum: Long, lower: Long, upper: Long): Long = when {
    sum < lower -> lower - sum
    sum > upper -> sum - upper
    else -> 0L
}

internal inline fun reifiedDegree(aux: Boolean, holds: Boolean, violatedDegree: () -> Int): Int = when {
    aux == holds -> 0
    aux -> violatedDegree()
    else -> 1
}

internal fun snapLinearTarget(op: LinearOp, bound: Long, coeff: Long, sumWithout: Long, wantHolds: Boolean): Long? {
    if (coeff == 0L) return null
    val numerator = bound - sumWithout
    val targetEq = numerator / coeff
    return when (op) {
        LinearOp.EQ -> when {
            wantHolds && numerator % coeff != 0L -> null
            wantHolds -> targetEq
            else -> targetEq + 1
        }

        LinearOp.LE, LinearOp.GE -> if ((op == LinearOp.LE) == (coeff > 0L)) {
            numerator.floorDiv(coeff) + if (wantHolds) 0L else 1L
        } else {
            ceilDivLong(numerator, coeff) - if (wantHolds) 0L else 1L
        }

        LinearOp.NE -> when {
            wantHolds -> if (numerator % coeff == 0L) targetEq + 1 else null
            numerator % coeff == 0L -> targetEq
            else -> null
        }
    }
}

internal fun snapLinearTarget(
    op: LinearOp,
    bound: Long,
    coeff: Long,
    sumWithout: Long,
    wantHolds: Boolean,
    domain: IntDomain,
): Long? {
    val target = snapLinearTarget(op, bound, coeff, sumWithout, wantHolds) ?: return null
    val roundDown = when (op) {
        LinearOp.LE -> (coeff > 0L) == wantHolds
        LinearOp.GE -> (coeff < 0L) == wantHolds
        LinearOp.EQ, LinearOp.NE -> return domain.clamp(target)
    }
    return (if (roundDown) domain.floorOrNull(target) else domain.ceilingOrNull(target)) ?: domain.clamp(target)
}

internal fun buildSignedWeightByVar(weights: LongConstList, literals: IntArray): IntLongMap {
    val signs = MutableIntLongMap()
    for (i in literals.indices) {
        val v = Lit.variable(literals[i])
        val w = weights.at(i)
        signs.addTo(v, if (Lit.isPositive(literals[i])) w else -w)
    }
    val keys = IntArrayList(signs.size)
    val values = LongArrayList(signs.size)
    signs.forEach { k, value ->
        keys.add(k)
        values.add(value)
    }
    return IntLongMap.build(keys = keys.toIntArray(), values = values.toLongArray(), absent = 0)
}

internal fun weightedTrueSum(state: LocalSearchState, weights: LongConstList, literals: IntArray): Long {
    var sum = 0L
    for (i in literals.indices) {
        if (Lit.evaluate(literals[i], state.assignment.boolValue(Lit.variable(literals[i])))) sum += weights.at(i)
    }
    return sum
}

internal fun signedFlipDelta(state: LocalSearchState, signedByVar: IntLongMap, boolVar: Int, current: Boolean): Long {
    val signed = signedByVar[boolVar]
    if (signed == 0L) return 0L
    val pre = if (current) state.assignment.boolValue(boolVar) else !state.assignment.boolValue(boolVar)
    return if (pre) -signed else signed
}

// Moves one variable's break and make counts from the score change its flip had to the one it has.
internal fun LocalSearchState.updateBreakMake(boolVar: Int, preDelta: Int, postDelta: Int) {
    if ((preDelta > 0) != (postDelta > 0)) {
        if (postDelta > 0) boolBreakCount[boolVar]++ else boolBreakCount[boolVar]--
    }
    if ((preDelta < 0) != (postDelta < 0)) {
        if (postDelta < 0) boolMakeCount[boolVar]++ else boolMakeCount[boolVar]--
    }
}

// The open sides of a range that a one-sided comparison leaves.
internal const val PB_NO_LOWER = Long.MIN_VALUE
internal const val PB_NO_UPPER = Long.MAX_VALUE

internal fun PbOp.lower(bound: Long): Long = if (this == PbOp.LE) PB_NO_LOWER else bound

internal fun PbOp.upper(bound: Long): Long = if (this == PbOp.GE) PB_NO_UPPER else bound

internal fun buildParityByVar(boolVars: IntArray, literals: IntArray): CoeffLookup {
    val parities = IntArray(boolVars.size)
    for (i in boolVars.indices) {
        var n = 0
        for (lit in literals) if (Lit.variable(lit) == boolVars[i]) n++
        parities[i] = n and 1
    }
    return CoeffLookup.build(boolVars, parities)
}

internal inline fun nonReifiedBoolUpdateBreakMakeLoop(
    state: LocalSearchState,
    flippedVar: Int,
    signedForVar: (Int) -> Long,
    boolVars: IntArray,
    oldSum: Long,
    newSum: Long,
    degreeAt: (sum: Long, softCap: Int) -> Int,
) {
    val cap = state.violationSoftCap
    val oldDeg = degreeAt(oldSum, cap)
    val newDeg = degreeAt(newSum, cap)
    for (u in boolVars) {
        val signedU = signedForVar(u)
        if (signedU == 0L) continue
        val uPost = state.assignment.boolValue(u)
        val uPre = if (u == flippedVar) !uPost else uPost
        val oldChangeU = if (uPre) -signedU else signedU
        val newChangeU = if (uPost) -signedU else signedU
        val preDelta = degreeAt(oldSum + oldChangeU, cap) - oldDeg
        val postDelta = degreeAt(newSum + newChangeU, cap) - newDeg
        state.updateBreakMake(u, preDelta, postDelta)
    }
}
