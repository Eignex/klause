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
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntLongMap
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.subExactOrNull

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

internal fun buildSignedWeightByVar(weights: LongConstList, literals: IntArray, exclude: Int = -1): IntLongMap {
    val signs = MutableIntLongMap()
    for (i in literals.indices) {
        val v = Lit.variable(literals[i])
        if (v == exclude) continue
        val w = weights.at(i)
        val s = if (Lit.isPositive(literals[i])) w else -w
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

internal fun signedFlipDelta(state: LocalSearchState, signedByVar: IntLongMap, boolVar: Int, current: Boolean): Long {
    val signed = signedByVar[boolVar]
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
): Int {
    val aux = state.assignment.boolValue(auxBoolVar)
    val total = state.longPayload[factorId]
    val cap = state.violationSoftCap
    return if (boolVar == auxBoolVar) {
        val change = signedFlipDelta(state, signedByVar, auxBoolVar, current = true)
        degreeAt(total + change, !aux, cap) - degreeAt(total, aux, cap)
    } else {
        val change = signedFlipDelta(state, signedByVar, boolVar, current = true)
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
): Int {
    val oldTotal = state.longPayload[factorId]
    val cap = state.violationSoftCap
    if (boolVar == auxBoolVar) {
        val change = signedFlipDelta(state, signedByVar, auxBoolVar, current = false)
        val newTotal = oldTotal + change
        if (change != 0L) state.longPayload[factorId] = newTotal
        val newAux = state.assignment.boolValue(auxBoolVar)
        return degreeAt(newTotal, newAux, cap) - degreeAt(oldTotal, !newAux, cap)
    }
    val change = signedFlipDelta(state, signedByVar, boolVar, current = false)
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
) {
    val newTotal = state.longPayload[factorId]
    val newAux = state.assignment.boolValue(auxBoolVar)
    val oldAux: Boolean
    val oldTotal: Long
    if (flippedVar == auxBoolVar) {
        oldAux = !newAux
        val signedAux = signedByVar[auxBoolVar]
        oldTotal = if (signedAux == 0L) newTotal else newTotal - if (newAux) signedAux else -signedAux
    } else {
        oldAux = newAux
        val signedFlipped = signedByVar[flippedVar]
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
            val signedAux = signedByVar[auxBoolVar]
            val preChangeAux = if (signedAux == 0L) 0L else if (oldAux) -signedAux else signedAux
            val postChangeAux = if (signedAux == 0L) 0L else if (newAux) -signedAux else signedAux
            preDelta = degreeAt(oldTotal + preChangeAux, !oldAux, cap) - oldDeg
            postDelta = degreeAt(newTotal + postChangeAux, !newAux, cap) - newDeg
        } else {
            val signedU = signedByVar[u]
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
): IntArray? = if (state.booleanReasons.storesAntecedents) {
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

// Directional, slack-lifted PB explanation: cites only assigned literals pushing the violated bound
// (`useLo` for `sumLo > bound` / `LE`, `!useLo` for `sumHi < bound` / `GE`) and drops highest-level
// terms whose weight fits inside `slack` when variables are distinct.
@Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
internal fun pbDirectionalAntecedents(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    useLo: Boolean,
    slack: Long,
    excludeVar: Int,
    extraLit: Int,
    assignedSnapshot: ByteArray? = null,
    snapshotHasDuplicates: Boolean = false,
): IntArray? {
    val seen = state.pbAntecedentSeen
    val cited = state.pbAntecedentBuf
    seen.clear()
    cited.clear()
    val extraVar = if (extraLit != Lit.NONE) Lit.variable(extraLit) else -1
    var hasDuplicates = snapshotHasDuplicates
    if (assignedSnapshot == null) {
        for (k in literals.indices) {
            if (!seen.add(Lit.variable(literals[k]))) hasDuplicates = true
        }
        seen.clear()
    }
    for (k in literals.indices) {
        val w = coefficients.at(k)
        if (w == 0L) continue
        val lit = literals[k]
        val v = Lit.variable(lit)
        if (v == excludeVar || v == extraVar) continue
        val assigned = if (assignedSnapshot != null) {
            val tag = assignedSnapshot[k].toInt()
            if (tag < 0) continue
            tag == 1
        } else {
            state.boolValues[v] ?: continue
        }
        if (pbTighteningDelta(w, lit, assigned, useLo) == 0L) continue
        if (seen.add(v)) cited.add(k)
    }
    val allowLift = slack > 0L && !hasDuplicates && cited.size > 0
    val order = if (allowLift) {
        val reasons = state.booleanReasons
        argsortByIntKey(cited.size) { -reasons.levelAt(Lit.variable(literals[cited[it]])) }
    } else {
        null
    }
    var remaining = if (allowLift) slack else 0L
    val out = IntArrayList(cited.size + if (extraLit != Lit.NONE) 1 else 0)
    if (extraLit != Lit.NONE) out.add(extraLit)
    for (j in 0 until cited.size) {
        val k = cited[order?.get(j) ?: j]
        val lit = literals[k]
        val v = Lit.variable(lit)
        val assigned = if (assignedSnapshot != null) {
            assignedSnapshot[k].toInt() == 1
        } else {
            checkNotNull(state.boolValues[v])
        }
        val w = coefficients.at(k)
        if (remaining > 0L && w != Long.MIN_VALUE) {
            val delta = pbTighteningDelta(w, lit, assigned, useLo)
            if (delta in 1L..remaining) {
                remaining -= delta
                continue
            }
        }
        out.add(Lit.make(v, !assigned))
    }
    return if (out.isEmpty()) null else out.toIntArray()
}

private fun pbTighteningDelta(w: Long, lit: Int, assigned: Boolean, useLo: Boolean): Long {
    val evalTrue = Lit.evaluate(lit, assigned)
    return if (useLo) {
        when {
            w > 0L -> if (evalTrue) w else 0L
            w < 0L -> if (!evalTrue) (if (w == Long.MIN_VALUE) Long.MAX_VALUE else -w) else 0L
            else -> 0L
        }
    } else {
        when {
            w > 0L -> if (!evalTrue) w else 0L
            w < 0L -> if (evalTrue) (if (w == Long.MIN_VALUE) Long.MAX_VALUE else -w) else 0L
            else -> 0L
        }
    }
}

internal fun pbStrictSlack(greater: Long, lesser: Long): Long {
    val diff = subExactOrNull(greater, lesser) ?: return Long.MAX_VALUE
    return if (diff > 0L) diff - 1L else 0L
}

internal fun pbNonStrictSlack(greaterOrEqual: Long, lesserOrEqual: Long): Long {
    val diff = subExactOrNull(greaterOrEqual, lesserOrEqual) ?: return Long.MAX_VALUE
    return if (diff > 0L) diff else 0L
}

internal fun pbConflictAntecedents(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    op: PbOp,
    bound: Long,
    extraLit: Int = Lit.NONE,
): IntArray? {
    val range = pbSumRange(state, coefficients, literals)
    return when {
        (op == PbOp.LE || op == PbOp.EQ) && range.lo > bound ->
            pbDirectionalAntecedents(state, coefficients, literals, useLo = true,
                slack = pbStrictSlack(range.lo, bound), excludeVar = -1, extraLit = extraLit) ?: emptyIntArray()

        (op == PbOp.GE || op == PbOp.EQ) && range.hi < bound ->
            pbDirectionalAntecedents(state, coefficients, literals, useLo = false,
                slack = pbStrictSlack(bound, range.hi), excludeVar = -1, extraLit = extraLit) ?: emptyIntArray()

        else -> pbFalseFormAntecedents(state, literals, excludeVar = -1, extraLit = extraLit) ?: emptyIntArray()
    }
}

@Suppress("LongParameterList")
internal fun pbReifiedPinAntecedents(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    op: PbOp,
    bound: Long,
    sumLo: Long,
    sumHi: Long,
    alwaysHolds: Boolean,
    excludeVar: Int,
): IntArray? {
    if (!state.booleanReasons.storesAntecedents) return null
    return if (alwaysHolds) {
        when (op) {
            PbOp.LE -> pbDirectionalAntecedents(state, coefficients, literals, useLo = false,
                slack = pbNonStrictSlack(bound, sumHi), excludeVar = excludeVar, extraLit = Lit.NONE)

            PbOp.GE -> pbDirectionalAntecedents(state, coefficients, literals, useLo = true,
                slack = pbNonStrictSlack(sumLo, bound), excludeVar = excludeVar, extraLit = Lit.NONE)

            PbOp.EQ -> pbFalseFormAntecedents(state, literals, excludeVar = excludeVar, extraLit = Lit.NONE)
        }
    } else {
        when {
            (op == PbOp.LE || op == PbOp.EQ) && sumLo > bound ->
                pbDirectionalAntecedents(state, coefficients, literals, useLo = true,
                    slack = pbStrictSlack(sumLo, bound), excludeVar = excludeVar, extraLit = Lit.NONE)

            (op == PbOp.GE || op == PbOp.EQ) && sumHi < bound ->
                pbDirectionalAntecedents(state, coefficients, literals, useLo = false,
                    slack = pbStrictSlack(bound, sumHi), excludeVar = excludeVar, extraLit = Lit.NONE)

            else -> pbFalseFormAntecedents(state, literals, excludeVar = excludeVar, extraLit = Lit.NONE)
        }
    }
}

// extraLit threads a reif-var pin into each implied propagation's antecedents (Lit.NONE = none).
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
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
    // Snapshot the pre-fire assignment lazily on the first forced literal so later pins in the same
    // fire cite only the pre-fire state that produced `sumLo`/`sumHi`.
    var assignedSnapshot: ByteArray? = null
    var snapshotHasDuplicates = false
    val needsAntecedents = state.booleanReasons.storesAntecedents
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
            val ant = if (needsAntecedents) {
                if (assignedSnapshot == null) {
                    val snap = ByteArray(literals.size)
                    val seen = state.pbAntecedentSeen
                    seen.clear()
                    for (k in literals.indices) {
                        val vk = Lit.variable(literals[k])
                        if (!seen.add(vk)) snapshotHasDuplicates = true
                        snap[k] = when (state.boolValues[vk]) {
                            true -> 1
                            false -> 0
                            null -> -1
                        }
                    }
                    assignedSnapshot = snap
                }
                val useLo: Boolean
                val slack: Long
                if (!trueOk) {
                    if (op == PbOp.LE || (op == PbOp.EQ && otherLo + w > bound)) {
                        useLo = true
                        slack = pbStrictSlack(otherLo + w, bound)
                    } else {
                        useLo = false
                        slack = pbStrictSlack(bound, otherHi + w)
                    }
                } else {
                    if (op == PbOp.GE || (op == PbOp.EQ && otherHi < bound)) {
                        useLo = false
                        slack = pbStrictSlack(bound, otherHi)
                    } else {
                        useLo = true
                        slack = pbStrictSlack(otherLo, bound)
                    }
                }
                pbDirectionalAntecedents(
                    state, coefficients, literals, useLo, slack,
                    excludeVar = v, extraLit = extraLit,
                    assignedSnapshot = assignedSnapshot, snapshotHasDuplicates = snapshotHasDuplicates,
                )
            } else {
                null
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
