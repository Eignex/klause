package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

// The Boolean terms `weights(k)·bool(vars(k))` of an objective cutoff. A term off its minimizing value raises the least
// activity by its magnitude `|weights(k)|`; `byWeight` lists the terms heaviest first.
internal class CutoffBoolTerms private constructor(val vars: IntArray, val weights: LongArray, order: IntArray?) {
    constructor(vars: IntArray, weights: LongArray) : this(vars, weights, null)

    // Magnitudes compare unsigned, so a weight of Long.MIN_VALUE, whose magnitude 2^63 reads negative, sorts heaviest.
    val byWeight: IntArray = order
        ?: argsortBy(vars.size) { a, b -> magnitude(b).toULong().compareTo(magnitude(a).toULong()) }

    // The [count] terms whose `slot(k)` is not -1, each at index `slot(k)`, still heaviest first without a sort.
    fun restrictedTo(slot: IntArray, count: Int): CutoffBoolTerms {
        val keptVars = IntArray(count)
        val keptWeights = LongArray(count)
        for (k in vars.indices) {
            val at = slot[k]
            if (at < 0) continue
            keptVars[at] = vars[k]
            keptWeights[at] = weights[k]
        }
        val order = IntArray(count)
        var next = 0
        for (k in byWeight) if (slot[k] >= 0) order[next++] = slot[k]
        return CutoffBoolTerms(keptVars, keptWeights, order)
    }

    // Unsigned: Long.MIN_VALUE stands for 2^63.
    fun magnitude(k: Int): Long = if (weights[k] < 0L) -weights[k] else weights[k]

    fun minimizingLiteral(k: Int): Int = Lit.make(vars[k], weights[k] < 0L)

    fun off(state: PropagationState, k: Int): Boolean {
        val v = vars[k]
        return state.boolAssignedAt(v) && state.boolValueAt(v) == (weights[k] > 0L)
    }

    // Append the false minimizing literal of every term off its minimizing value at trail position [atTrail] (now
    // when negative), except [excluded] and values set at or below the binding top, and return the weight left out.
    // A deduction whose least activity passed its limit by [excess] + 1 still follows from terms weighing [excess]
    // less, so terms set below [atLevel] are left out, lightest first, while their total stays within [excess]. Every
    // term set at [atLevel] stays: a learned clause resolves those away, while each one left in from a lower level
    // would enter it.
    fun premises(
        state: PropagationState,
        atTrail: Int,
        atLevel: Int,
        excluded: Int,
        excess: Long,
        out: IntArrayList,
    ): Long {
        var remaining = excess
        for (i in byWeight.size - 1 downTo 0) {
            state.work++
            val k = byWeight[i]
            if (k == excluded || !off(state, k)) continue
            val v = vars[k]
            val level = state.booleanReasons.levelAt(v)
            if (level <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
            val magnitude = magnitude(k)
            if (level < atLevel && magnitude in 0L..remaining) {
                remaining -= magnitude
                continue
            }
            out.add(minimizingLiteral(k))
        }
        return excess - remaining
    }
}

// The overshoot a reason may leave uncited, which an exact bound can put past 64 bits; citing more stays sound.
internal fun cutoffExcess(overshoot: BigInt): Long = when {
    overshoot <= BIG_ZERO -> 0L
    overshoot.fitsLong() -> overshoot.toLongExact()
    else -> Long.MAX_VALUE
}

internal fun writeCutoffExcess(out: IntArray, at: Int, excess: Long) {
    out[at] = (excess ushr Int.SIZE_BITS).toInt()
    out[at + 1] = excess.toInt()
}

internal fun readCutoffExcess(payload: IntArray, at: Int): Long =
    (payload[at].toLong() shl Int.SIZE_BITS) or (payload[at + 1].toLong() and 0xFFFFFFFFL)
