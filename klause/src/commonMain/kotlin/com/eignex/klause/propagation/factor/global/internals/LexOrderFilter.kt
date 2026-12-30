package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.util.collections.IntArrayList

// Bounds over integer variables and, from id [firstBool] on, Boolean variables read as the domain [0,1].
internal class TypedBounds(private val firstBool: Int = Int.MAX_VALUE) {

    fun min(state: PropagationState, v: Int): Long =
        if (v >= firstBool) (if (state.boolValues[v - firstBool] == true) 1L else 0L) else state.intDomains[v].min

    fun max(state: PropagationState, v: Int): Long =
        if (v >= firstBool) (if (state.boolValues[v - firstBool] == false) 0L else 1L) else state.intDomains[v].max

    fun tightenMax(state: PropagationState, v: Int, bound: Long, reason: IntArray?): Boolean = if (v >= firstBool) {
        bound >= 1 || state.pinBool(v - firstBool, false, reason)
    } else {
        state.tightenIntMax(v, bound, reason)
    }

    fun tightenMin(state: PropagationState, v: Int, bound: Long, reason: IntArray?): Boolean = if (v >= firstBool) {
        bound <= 0 || state.pinBool(v - firstBool, true, reason)
    } else {
        state.tightenIntMin(v, bound, reason)
    }

    // The current bounds of [vars] as reason literals, or null when they are all root facts.
    fun reason(state: PropagationState, vars: IntArray): IntArray? {
        if (vars.none { it >= firstBool }) return state.composeIntVarAtomAntecedents(vars)
        val ints = IntArrayList(vars.size)
        for (v in vars) if (v < firstBool) ints.add(v)
        val cited = ReasonLiterals()
        cited.addAll(state.composeIntVarAtomAntecedents(ints))
        for (v in vars) {
            if (v < firstBool) continue
            state.boolValues[v - firstBool]?.let { cited.add(Lit.make(v - firstBool, !it)) }
        }
        return cited.literalsOrNull()
    }
}

// Filters `left ≤lex right` over the first [length] positions. When all of them are equal, the order holds only
// under [equalityAllowed].
//
// Frisch, Hnich, Kiziltan, Miguel, Walsh, "Global Constraints for Lexicographic Orderings", CP 2002,
// https://doi.org/10.1007/3-540-46135-3_7. `α` (`a`) is the first position not pinned to a common value; `β` (`b`)
// the most significant index from which the suffix is forced `left ≥ right`, or none when the suffix may stay equal.
// `β = α + 1` forces a strict step at `α`; `β ≤ α` is a contradiction.
internal class LexOrderFilter(
    private val left: IntArray,
    private val right: IntArray,
    private val length: Int,
    private val equalityAllowed: Boolean,
    private val bounds: TypedBounds,
) {
    // Null when the order can hold, or else the variables whose current bounds refute it.
    fun propagate(state: PropagationState): IntArray? {
        var a = 0
        while (true) {
            while (a < length && fixedEqual(state, a)) a++
            if (a == length) return if (equalityAllowed) null else premises(length - 1)
            if (leftMax(state, a) < rightMin(state, a)) return null

            var end = a
            while (end < length && leftMin(state, end) <= rightMax(state, end)) end++
            val strictStep = if (end == length && equalityAllowed) {
                false
            } else {
                var b = end
                while (b > a && leftMin(state, b - 1) == rightMax(state, b - 1)) b--
                if (b == a) return premises(end)
                b == a + 1
            }

            val margin = if (strictStep) 1L else 0L
            val newLeftMax = rightMax(state, a) - margin
            val newRightMin = leftMin(state, a) + margin
            if (newLeftMax < leftMax(state, a) || newRightMin > rightMin(state, a)) {
                val premises = premises(if (strictStep) end else a)
                val reason = bounds.reason(state, premises)
                val consistent = (newLeftMax >= leftMax(state, a) ||
                    bounds.tightenMax(state, left[a], newLeftMax, reason)) &&
                    (newRightMin <= rightMin(state, a) || bounds.tightenMin(state, right[a], newRightMin, reason))
                if (!consistent) return premises
            }
            if (!fixedEqual(state, a)) return null
        }
    }

    private fun leftMin(state: PropagationState, at: Int) = bounds.min(state, left[at])
    private fun leftMax(state: PropagationState, at: Int) = bounds.max(state, left[at])
    private fun rightMin(state: PropagationState, at: Int) = bounds.min(state, right[at])
    private fun rightMax(state: PropagationState, at: Int) = bounds.max(state, right[at])

    private fun fixedEqual(state: PropagationState, at: Int): Boolean {
        val value = leftMin(state, at)
        return value == leftMax(state, at) && value == rightMin(state, at) && value == rightMax(state, at)
    }

    // Both sides of every position up to [last]. The fixed-equal prefix and the `α` pair always count, and for a
    // strict step so does the scanned suffix. A superset is sound; bounds that hold at the root drop out.
    private fun premises(last: Int): IntArray {
        val positions = minOf(last, length - 1) + 1
        return IntArray(2 * positions) { if (it % 2 == 0) left[it / 2] else right[it / 2] }
    }
}
