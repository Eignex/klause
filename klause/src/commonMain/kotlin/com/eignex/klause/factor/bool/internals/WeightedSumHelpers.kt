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
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.util.ceilDivLong
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntLongMap
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.abs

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
    return when {
        (evalTrue == useLo) != (w > 0L) -> 0L
        w == Long.MIN_VALUE -> Long.MAX_VALUE
        else -> abs(w)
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
    lower: Long,
    upper: Long,
    extraLit: Int = Lit.NONE,
): IntArray? {
    val range = pbSumRange(state, coefficients, literals)
    return pbRefutingAntecedents(
        state, coefficients, literals, lower, upper, range.lo, range.hi, excludeVar = -1, extraLit,
    ) ?: emptyIntArray()
}

// Why a row whose sum lies in [lo, hi] misses [lower, upper]; an undecided range cites every assigned literal.
@Suppress("LongParameterList")
private fun pbRefutingAntecedents(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    lower: Long,
    upper: Long,
    lo: Long,
    hi: Long,
    excludeVar: Int,
    extraLit: Int,
    assignedSnapshot: ByteArray? = null,
    snapshotHasDuplicates: Boolean = false,
): IntArray? {
    val useLo = lo > upper
    if (!useLo && hi >= lower) return pbFalseFormAntecedents(state, literals, excludeVar, extraLit)
    val slack = if (useLo) pbStrictSlack(lo, upper) else pbStrictSlack(lower, hi)
    return pbDirectionalAntecedents(
        state, coefficients, literals, useLo, slack, excludeVar, extraLit, assignedSnapshot, snapshotHasDuplicates,
    )
}

@Suppress("LongParameterList")
internal fun pbReifiedPinAntecedents(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    lower: Long,
    upper: Long,
    range: PbSumRange,
    alwaysHolds: Boolean,
    excludeVar: Int,
): IntArray? {
    if (!state.booleanReasons.storesAntecedents) return null
    return when {
        !alwaysHolds -> pbRefutingAntecedents(
            state, coefficients, literals, lower, upper, range.lo, range.hi, excludeVar, extraLit = Lit.NONE,
        )

        lower == PB_NO_LOWER -> pbDirectionalAntecedents(state, coefficients, literals, useLo = false,
            slack = pbNonStrictSlack(upper, range.hi), excludeVar = excludeVar, extraLit = Lit.NONE)

        upper == PB_NO_UPPER -> pbDirectionalAntecedents(state, coefficients, literals, useLo = true,
            slack = pbNonStrictSlack(range.lo, lower), excludeVar = excludeVar, extraLit = Lit.NONE)

        else -> pbFalseFormAntecedents(state, literals, excludeVar = excludeVar, extraLit = Lit.NONE)
    }
}

// extraLit threads a reif-var pin into each implied propagation's antecedents (Lit.NONE = none).
@Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "LongParameterList")
internal fun propagatePbBounds(
    state: PropagationState,
    coefficients: LongConstList,
    literals: IntArray,
    lower: Long,
    upper: Long,
    range: PbSumRange = pbSumRange(state, coefficients, literals),
    extraLit: Int = Lit.NONE,
): Boolean {
    val sumLo = range.lo
    val sumHi = range.hi
    if (!pbFeasible(lower, upper, sumLo, sumHi)) return false
    // No single literal can use up the slack on either side.
    if (sumLo + range.widest <= upper && sumHi - range.widest >= lower) return true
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
        val trueOk = pbFeasible(lower, upper, otherLo + w, otherHi + w)
        val falseOk = pbFeasible(lower, upper, otherLo, otherHi)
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
                val refuted = if (trueOk) 0L else w
                pbRefutingAntecedents(
                    state, coefficients, literals, lower, upper, otherLo + refuted, otherHi + refuted,
                    excludeVar = v, extraLit, assignedSnapshot, snapshotHasDuplicates,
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

// The open sides of a range that a one-sided comparison leaves.
internal const val PB_NO_LOWER = Long.MIN_VALUE
internal const val PB_NO_UPPER = Long.MAX_VALUE

internal fun PbOp.lower(bound: Long): Long = if (this == PbOp.LE) PB_NO_LOWER else bound

internal fun PbOp.upper(bound: Long): Long = if (this == PbOp.GE) PB_NO_UPPER else bound

internal fun pbFeasible(lower: Long, upper: Long, lo: Long, hi: Long): Boolean = lo <= upper && hi >= lower

// The reachable sums, and the largest change a single unassigned literal makes to either end.
internal class PbSumRange(val lo: Long, val hi: Long, val widest: Long)

internal fun pbSumRange(state: PropagationState, coefficients: LongConstList, literals: IntArray): PbSumRange {
    var lo = 0L
    var hi = 0L
    var widest = 0L
    for (i in literals.indices) {
        val w = coefficients.at(i)
        val v = Lit.variable(literals[i])
        val b = state.boolValues[v]
        when {
            b == null -> {
                lo += minOf(0L, w)
                hi += maxOf(0L, w)
                widest = maxOf(widest, abs(w))
            }

            Lit.evaluate(literals[i], b) -> {
                lo += w
                hi += w
            }

            else -> {}
        }
    }
    return PbSumRange(lo, hi, widest)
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
