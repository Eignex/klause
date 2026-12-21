package com.eignex.klause.factor.global.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RETAINED_REASON_TERMS
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet

internal class HallReasonScratch {
    val values = LongHashSet()
    val literals = IntArrayList()
    private val seen = IntHashSet()

    fun add(lit: Int) {
        if (lit != Lit.NONE && seen.add(lit)) literals.add(lit)
    }

    fun clear() {
        values.clear()
        literals.clear()
        seen.clear()
    }
}

internal inline fun PropagationState.withHallScratch(build: HallReasonScratch.() -> Unit): IntArray {
    val scratch = hallReasonScratch ?: HallReasonScratch()
    // Resolving a historical bound can request another explanation in this state.
    hallReasonScratch = null
    scratch.build()
    val reason = scratch.literals.toIntArray()
    if (scratch.values.size <= RETAINED_REASON_TERMS && reason.size <= RETAINED_REASON_TERMS) {
        scratch.clear()
        hallReasonScratch = scratch
    }
    return reason
}

// A fixed operand occupies one value under any translation. Neither bound can lift.
internal fun PropagationState.fixedHallReason(v: Int, value: Long, trail: Int, level: Int): IntArray {
    val lo = boundLiteral(v, true, value, trail, level)
    val hi = boundLiteral(v, false, value, trail, level)
    return when {
        lo == Lit.NONE && hi == Lit.NONE -> emptyIntArray()
        lo == Lit.NONE -> intArrayOf(hi)
        hi == Lit.NONE || hi == lo -> intArrayOf(lo)
        else -> intArrayOf(lo, hi)
    }
}

// Reason that hall is confined to the union of its domains: per variable, its bound lifted to the nearest value
// outside the union and each hole the union lacks. Holes inside the union and variables outside hall play no part.
internal fun hallReason(state: PropagationState, hall: IntArray, premises: IntArray): IntArray? {
    val now = state.undo.size
    val reason = if (hall.size == 1 && premises.isEmpty() && state.intDomains[hall[0]].isFixed) {
        state.fixedHallReason(hall[0], state.intDomains[hall[0]].min, now, state.currentLevel)
    } else {
        state.withHallScratch {
            for (x in hall) state.intDomains[x].values.forEachValue { values.add(it) }
            for (x in hall) {
                val d = state.intDomains[x]
                val root = state.rootDomains[x]
                var lo = d.min
                while (lo > root.min && root.lower(lo) in values) lo = root.lower(lo)
                if (lo > root.min) add(state.boundLiteral(x, true, lo, now, state.currentLevel))
                var hi = d.max
                while (hi < root.max && root.higher(hi) in values) hi = root.higher(hi)
                if (hi < root.max) add(state.boundLiteral(x, false, hi, now, state.currentLevel))
                if (d.holeCount == 0L) continue
                d.forEachHole { k ->
                    if (k !in values && k in root) {
                        if (state.undoLogging) add(state.exclusionLiteral(x, k, now))
                        else add(Lit.make(state.atomVarEq(x, k), true))
                    }
                }
            }
            premises.forEach { add(it) }
        }
    }
    return if (reason.isEmpty() && state.currentLevel == 0) null else reason
}

internal inline fun countPresentOccurrences(
    vars: IntArray,
    intVar: Int,
    state: LocalSearchState,
    crossinline isPresent: (state: LocalSearchState, idx: Int) -> Boolean,
): Int {
    var c = 0
    for (i in vars.indices) if (vars[i] == intVar && isPresent(state, i)) c++
    return c
}
