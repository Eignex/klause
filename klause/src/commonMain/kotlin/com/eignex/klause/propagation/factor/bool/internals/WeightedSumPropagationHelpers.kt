package com.eignex.klause.propagation.factor.bool.internals

import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.propagation.PropagationState
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.abs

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

        lower == PB_NO_LOWER -> pbDirectionalAntecedents(
            state, coefficients, literals, useLo = false,
            slack = pbNonStrictSlack(upper, range.hi), excludeVar = excludeVar, extraLit = Lit.NONE,
        )

        upper == PB_NO_UPPER -> pbDirectionalAntecedents(
            state, coefficients, literals, useLo = true,
            slack = pbNonStrictSlack(range.lo, lower), excludeVar = excludeVar, extraLit = Lit.NONE,
        )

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
