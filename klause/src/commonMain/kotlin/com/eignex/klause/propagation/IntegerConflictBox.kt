package com.eignex.klause.propagation

import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigInt

// The bounds an integer conflict-row derivation reads. A side reads the bound standing at trail prefix [cursor],
// unless it is pinned: then it reads the bound standing at its own prefix, so the row keeps relying on a bound the
// walk declined to resolve after the cursor passes below the event that set it. Every read is a bound some prefix of
// the current path held, so the box is never tighter than the live domains. The box only guides the derivation; no
// bound it reads becomes a premise of a learned row.
internal class IntegerConflictBox(private val state: PropagationState, private val budget: ArithmeticLearningBudget) {
    var cursor: Int = state.undo.size

    private val pins = MutableLongIntMap()
    val pinned: Boolean get() = !pins.isEmpty()
    private val pinCauses = MutableLongIntMap()
    private val excesses = mutableMapOf<IntegerConflictRow, Excess>()

    // The [IntegerEndpointDecline] ordinal a pinned side was kept for, or -1 when the side is not pinned.
    fun pinCause(variable: Int, lower: Boolean): Int =
        if (pins.isEmpty()) -1 else pinCauses.getOrDefault(key(variable, lower), -1)

    fun pin(variable: Int, lower: Boolean, position: Int, cause: IntegerEndpointDecline) {
        budget.spend(bytes = 32)
        val key = key(variable, lower)
        pins.put(key, position)
        pinCauses.put(key, cause.ordinal)
    }

    fun bound(variable: Int, lower: Boolean): Long {
        val position = if (pins.isEmpty()) cursor else pins.getOrDefault(key(variable, lower), cursor)
        if (position >= state.undo.size) {
            val live = state.intDomains[variable]
            return if (lower) live.min else live.max
        }
        return state.boundAt(variable, lower, position)
    }

    // Normalized rows recur across the attempts of one pivot and across pivots. Pins only accumulate, so the cursor
    // and the pin count identify the box an excess was read on.
    fun excess(row: IntegerConflictRow): BigInt {
        val cached = excesses[row]
        if (cached != null && cached.cursor == cursor && cached.pins == pins.size) return cached.value
        budget.spend(bytes = 64)
        val value = row.excess(state, budget, this)
        if (cached == null) {
            excesses[row] = Excess(cursor, pins.size, value)
        } else {
            cached.cursor = cursor
            cached.pins = pins.size
            cached.value = value
        }
        return value
    }

    private class Excess(var cursor: Int, var pins: Int, var value: BigInt)

    private fun key(variable: Int, lower: Boolean): Long = (variable.toLong() shl 1) or (if (lower) 1L else 0L)
}
