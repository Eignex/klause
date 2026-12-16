package com.eignex.klause.factor.bool.internals

import com.eignex.klause.factor.CoeffLookup
import com.eignex.klause.factor.arithmetic.internals.ceilDivLong
import com.eignex.klause.factor.arithmetic.internals.floorDivLong
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntLongMap
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap

internal fun linearHolds(sum: Long, op: LinearOp, bound: Long): Boolean = when (op) {
    LinearOp.LE -> sum <= bound
    LinearOp.EQ -> sum == bound
    LinearOp.GE -> sum >= bound
    LinearOp.NE -> sum != bound
}

internal fun linearDegree(sum: Long, op: LinearOp, bound: Long, softCap: Int): Int {
    val d = sum - bound
    return when (op) {
        LinearOp.LE -> if (d <= 0L) 0 else compressViolation(d, softCap)
        LinearOp.GE -> if (d >= 0L) 0 else compressViolation(-d, softCap)
        LinearOp.EQ -> if (d == 0L) 0 else compressViolation(if (d < 0L) -d else d, softCap)
        LinearOp.NE -> if (d != 0L) 0 else 1
    }
}

internal fun pbHolds(sum: Long, op: PbOp, bound: Long): Boolean = when (op) {
    PbOp.LE -> sum <= bound
    PbOp.GE -> sum >= bound
    PbOp.EQ -> sum == bound
}

internal fun pbDistance(sum: Long, op: PbOp, bound: Long): Long = when (op) {
    PbOp.LE -> if (sum > bound) sum - bound else 0L
    PbOp.GE -> if (sum < bound) bound - sum else 0L
    PbOp.EQ -> if (sum >= bound) sum - bound else bound - sum
}

internal inline fun reifiedDegree(aux: Boolean, holds: Boolean, violatedDegree: () -> Int): Int = when {
    aux == holds -> 0
    aux -> violatedDegree()
    else -> 1
}

internal fun linearResidual(sum: Long, op: LinearOp, bound: Long, softCap: Int): Int = when (op) {
    LinearOp.LE -> compressViolation(sum - bound, softCap)

    LinearOp.GE -> compressViolation(bound - sum, softCap)

    LinearOp.EQ -> {
        val d = sum - bound
        compressViolation(if (d < 0) -d else d, softCap)
    }

    LinearOp.NE -> 1
}

internal fun snapLinearTarget(op: LinearOp, bound: Long, coeff: Long, sumWithout: Long, wantHolds: Boolean): Long? {
    if (coeff == 0L) return null
    val c = coeff
    val numerator = bound - sumWithout
    val targetEq = numerator / c
    return when (op) {
        LinearOp.EQ -> when {
            wantHolds && numerator % c != 0L -> null
            wantHolds -> targetEq
            else -> targetEq + 1
        }

        LinearOp.LE -> if (wantHolds) {
            if (coeff > 0) floorDivLong(numerator, c) else ceilDivLong(numerator, c)
        } else {
            if (coeff > 0) floorDivLong(numerator, c) + 1 else ceilDivLong(numerator, c) - 1
        }

        LinearOp.GE -> if (wantHolds) {
            if (coeff > 0) ceilDivLong(numerator, c) else floorDivLong(numerator, c)
        } else {
            if (coeff > 0) ceilDivLong(numerator, c) - 1 else floorDivLong(numerator, c) + 1
        }

        LinearOp.NE -> when {
            wantHolds -> if (numerator % c == 0L) targetEq + 1 else null
            numerator % c == 0L -> targetEq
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

internal fun pbDegree(sum: Long, op: PbOp, bound: Long, softCap: Int): Int {
    if (pbHolds(sum, op, bound)) return 0
    return compressViolation(pbDistance(sum, op, bound), softCap)
}

internal fun buildSignedWeightByVar(weights: LongArray, literals: IntArray, exclude: Int = -1): IntLongMap {
    val signs = MutableIntLongMap()
    for (i in literals.indices) {
        val v = Lit.variable(literals[i])
        if (v == exclude) continue
        val s = if (Lit.isPositive(literals[i])) weights[i] else -weights[i]
        signs.addTo(v, s)
    }
    val keys = IntArrayList(signs.size)
    val values = LongArrayList(signs.size)
    signs.forEach { k, value ->
        keys.add(k)
        values.add(value)
    }
    return IntLongMap.build(
        keys = keys.toIntArray(),
        values = values.toLongArray(),
        absent = 0,
    )
}

private fun signedFlipDelta(state: LocalSearchState, signed: Long, boolVar: Int, current: Boolean): Long {
    if (signed == 0L) return 0L
    val pre = if (current) state.assignment.boolValue(boolVar) else !state.assignment.boolValue(boolVar)
    return if (pre) -signed else signed
}

internal inline fun reifiedBoolDelta(
    state: LocalSearchState,
    factorId: Int,
    boolVar: Int,
    auxBoolVar: Int,
    signedByVar: IntLongMap,
    degreeAt: (total: Long, aux: Boolean, softCap: Int) -> Int,
): Int = reifiedBoolDelta(state, factorId, boolVar, auxBoolVar, { signedByVar[it] }, degreeAt)

internal inline fun reifiedBoolDelta(
    state: LocalSearchState,
    factorId: Int,
    boolVar: Int,
    auxBoolVar: Int,
    signedForVar: (Int) -> Long,
    degreeAt: (total: Long, aux: Boolean, softCap: Int) -> Int,
): Int {
    val aux = state.assignment.boolValue(auxBoolVar)
    val total = state.longPayload[factorId]
    val cap = state.violationSoftCap
    return if (boolVar == auxBoolVar) {
        degreeAt(total, !aux, cap) - degreeAt(total, aux, cap)
    } else {
        val change = signedFlipDelta(state, signedForVar(boolVar), boolVar, current = true)
        degreeAt(total + change, aux, cap) - degreeAt(total, aux, cap)
    }
}

internal inline fun reifiedBoolApply(
    state: LocalSearchState,
    factorId: Int,
    boolVar: Int,
    auxBoolVar: Int,
    signedByVar: IntLongMap,
    degreeAt: (total: Long, aux: Boolean, softCap: Int) -> Int,
): Int = reifiedBoolApply(state, factorId, boolVar, auxBoolVar, { signedByVar[it] }, degreeAt)

internal inline fun reifiedBoolApply(
    state: LocalSearchState,
    factorId: Int,
    boolVar: Int,
    auxBoolVar: Int,
    signedForVar: (Int) -> Long,
    degreeAt: (total: Long, aux: Boolean, softCap: Int) -> Int,
): Int {
    val oldTotal = state.longPayload[factorId]
    val cap = state.violationSoftCap
    if (boolVar == auxBoolVar) {
        val newAux = state.assignment.boolValue(auxBoolVar)
        return degreeAt(oldTotal, newAux, cap) - degreeAt(oldTotal, !newAux, cap)
    }
    val change = signedFlipDelta(state, signedForVar(boolVar), boolVar, current = false)
    val newTotal = oldTotal + change
    state.longPayload[factorId] = newTotal
    val aux = state.assignment.boolValue(auxBoolVar)
    return degreeAt(newTotal, aux, cap) - degreeAt(oldTotal, aux, cap)
}

internal inline fun reifiedBoolUpdateBreakMake(
    state: LocalSearchState,
    factorId: Int,
    flippedVar: Int,
    auxBoolVar: Int,
    signedByVar: IntLongMap,
    boolVars: IntArray,
    degreeAt: (total: Long, aux: Boolean, softCap: Int) -> Int,
) = reifiedBoolUpdateBreakMake(
    state, factorId, flippedVar, auxBoolVar, { signedByVar[flippedVar] }, boolVars, { signedByVar[it] }, degreeAt,
)

internal inline fun reifiedBoolUpdateBreakMake(
    state: LocalSearchState,
    factorId: Int,
    flippedVar: Int,
    auxBoolVar: Int,
    signedForFlip: () -> Long,
    boolVars: IntArray,
    signedForMember: (Int) -> Long,
    degreeAt: (total: Long, aux: Boolean, softCap: Int) -> Int,
) {
    val newTotal = state.longPayload[factorId]
    val newAux = state.assignment.boolValue(auxBoolVar)
    val oldAux: Boolean
    val oldTotal: Long
    if (flippedVar == auxBoolVar) {
        oldAux = !newAux
        oldTotal = newTotal
    } else {
        oldAux = newAux
        val signedFlipped = signedForFlip()
        if (signedFlipped == 0L) return
        val flippedPost = state.assignment.boolValue(flippedVar)
        val changeV = if (flippedPost) signedFlipped else -signedFlipped
        oldTotal = newTotal - changeV
    }
    val cap = state.violationSoftCap
    val oldDeg = degreeAt(oldTotal, oldAux, cap)
    val newDeg = degreeAt(newTotal, newAux, cap)
    for (u in boolVars) {
        val preDelta: Int
        val postDelta: Int
        if (u == auxBoolVar) {
            preDelta = degreeAt(oldTotal, !oldAux, cap) - oldDeg
            postDelta = degreeAt(newTotal, !newAux, cap) - newDeg
        } else {
            val signedU = signedForMember(u)
            if (signedU == 0L) {
                preDelta = 0
                postDelta = 0
            } else {
                val uPost = state.assignment.boolValue(u)
                val uPre = if (u == flippedVar) !uPost else uPost
                val preChangeU = if (uPre) -signedU else signedU
                val postChangeU = if (uPost) -signedU else signedU
                preDelta = degreeAt(oldTotal + preChangeU, oldAux, cap) - oldDeg
                postDelta = degreeAt(newTotal + postChangeU, newAux, cap) - newDeg
            }
        }
        val preBreak = preDelta > 0
        val preMake = preDelta < 0
        val postBreak = postDelta > 0
        val postMake = postDelta < 0
        if (preBreak != postBreak) {
            if (postBreak) state.boolBreakCount[u]++ else state.boolBreakCount[u]--
        }
        if (preMake != postMake) {
            if (postMake) state.boolMakeCount[u]++ else state.boolMakeCount[u]--
        }
    }
}

internal fun pbPinAntecedents(
    state: PropagationState,
    literals: IntArray,
    excludeVar: Int,
    extraLit: Int,
): IntArray? = if (state.needsBoolPinAntecedents) {
    pbFalseFormAntecedents(state, literals, excludeVar, extraLit)
} else {
    null
}

internal fun pbFalseFormAntecedents(
    state: PropagationState,
    literals: IntArray,
    excludeVar: Int,
    extraLit: Int, // Lit.NONE == no extra literal
): IntArray? {
    val seen = state.pbAntecedentSeen
    val buf = state.pbAntecedentBuf
    seen.clear()
    buf.clear()
    if (extraLit != Lit.NONE) buf.add(extraLit)
    val extraVar = if (extraLit != Lit.NONE) Lit.variable(extraLit) else -1
    for (lit in literals) {
        val v = Lit.variable(lit)
        if (v == excludeVar || v == extraVar) continue
        if (!seen.add(v)) continue
        val b = state.boolValues[v] ?: continue
        buf.add(Lit.make(v, !b))
    }
    return if (buf.isEmpty()) null else buf.toIntArray()
}

// extraLit threads a reif-var pin into each implied propagation's antecedents (Lit.NONE = none).
internal fun propagatePbBounds(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    op: PbOp,
    bound: Long,
    extraLit: Int = Lit.NONE,
): Boolean {
    val range = pbSumRange(state, coefficients, literals)
    val sumLo = range.lo
    val sumHi = range.hi
    when (op) {
        PbOp.LE -> if (sumLo > bound) return false
        PbOp.GE -> if (sumHi < bound) return false
        PbOp.EQ -> if (sumLo > bound || sumHi < bound) return false
    }
    // A variable still free was also free at the start of this fire. Its contribution to the frozen
    // range is determined by its coefficient. The pins share one reason from that starting assignment.
    var ant: IntArray? = null
    var buildAntecedents = state.needsBoolPinAntecedents
    for (i in 0 until literals.size) {
        val w = coefficients.at(i)
        if (w == 0L) continue
        val v = Lit.variable(literals[i])
        if (state.boolValues[v] != null) continue
        val otherLo = sumLo - minOf(0L, w)
        val otherHi = sumHi - maxOf(0L, w)
        val trueOk = pbFeasible(op, otherLo + w, otherHi + w, bound)
        val falseOk = pbFeasible(op, otherLo, otherHi, bound)
        if (!trueOk && !falseOk) return false
        if (!trueOk || !falseOk) {
            if (buildAntecedents) {
                ant = pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = extraLit)
                buildAntecedents = false
            }
            val value = if (!trueOk) !Lit.isPositive(literals[i]) else Lit.isPositive(literals[i])
            if (!state.pinBool(v, value, ant)) return false
        }
    }
    return true
}

private fun pbFeasible(op: PbOp, lo: Long, hi: Long, bound: Long): Boolean = when (op) {
    PbOp.LE -> lo <= bound
    PbOp.GE -> hi >= bound
    PbOp.EQ -> lo <= bound && hi >= bound
}

internal class PbSumRange(val lo: Long, val hi: Long)

internal fun pbSumRange(state: PropagationState, coefficients: LongConstList, literals: IntArray): PbSumRange {
    var lo = 0L
    var hi = 0L
    for (i in literals.indices) {
        val w = coefficients.at(i)
        val v = Lit.variable(literals[i])
        val b = state.boolValues[v]
        when {
            b == null -> {
                lo += minOf(0L, w)
                hi += maxOf(0L, w)
            }

            Lit.evaluate(literals[i], b) -> {
                lo += w
                hi += w
            }

            else -> {}
        }
    }
    return PbSumRange(lo, hi)
}

internal fun buildParityByVar(boolVars: IntArray, literals: IntArray): CoeffLookup {
    val parities = IntArray(boolVars.size)
    for (i in boolVars.indices) {
        var n = 0
        for (lit in literals) if (Lit.variable(lit) == boolVars[i]) n++
        parities[i] = n and 1
    }
    return CoeffLookup.build(boolVars, parities)
}

internal fun buildSignedLitsByVar(literals: IntArray, exclude: Int = -1): IntLongMap {
    val signs = MutableIntLongMap()
    for (lit in literals) {
        val v = Lit.variable(lit)
        if (v == exclude) continue
        signs.addTo(v, if (Lit.isPositive(lit)) 1L else -1L)
    }
    val keys = IntArrayList(signs.size)
    val values = LongArrayList(signs.size)
    signs.forEach { k, value ->
        keys.add(k)
        values.add(value)
    }
    return IntLongMap.build(keys = keys.toIntArray(), values = values.toLongArray(), absent = 0)
}

internal inline fun nonReifiedBoolUpdateBreakMakeLoop(
    state: LocalSearchState,
    flippedVar: Int,
    signedByVar: IntLongMap,
    boolVars: IntArray,
    oldSum: Long,
    newSum: Long,
    degreeAt: (sum: Long, softCap: Int) -> Int,
) {
    val cap = state.violationSoftCap
    val oldDeg = degreeAt(oldSum, cap)
    val newDeg = degreeAt(newSum, cap)
    for (u in boolVars) {
        val signedU = signedByVar[u]
        if (signedU == 0L) continue
        val uPost = state.assignment.boolValue(u)
        val uPre = if (u == flippedVar) !uPost else uPost
        val oldChangeU = if (uPre) -signedU else signedU
        val newChangeU = if (uPost) -signedU else signedU
        val preDelta = degreeAt(oldSum + oldChangeU, cap) - oldDeg
        val postDelta = degreeAt(newSum + newChangeU, cap) - newDeg
        val preBreak = preDelta > 0
        val preMake = preDelta < 0
        val postBreak = postDelta > 0
        val postMake = postDelta < 0
        if (preBreak != postBreak) {
            if (postBreak) state.boolBreakCount[u]++ else state.boolBreakCount[u]--
        }
        if (preMake != postMake) {
            if (postMake) state.boolMakeCount[u]++ else state.boolMakeCount[u]--
        }
    }
}
