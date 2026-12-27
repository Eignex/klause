package com.eignex.klause.propagation

import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet

// Typed integer-domain change events, the scheduling substrate for advisor-style incremental propagation
// (M. Z. Lagerkvist, C. Schulte, "Advisors for Incremental Propagation", CP 2007,
// https://doi.org/10.1007/978-3-540-74970-7_30). A factor subscribed to `(intVar, kind)` wakes only on that
// change. `FIXED` is emitted in addition to the bound kind that caused it, so an assignment-only factor can
// subscribe to it alone.
//
// Soundness: the kind mask the mutators record must be a superset of the kinds that occurred. A missing bit
// drops a wake a factor relies on; an extra bit only over-wakes.
internal object IntEvent {
    const val LB_RAISED: Int = 0
    const val UB_LOWERED: Int = 1
    const val VALUE_REMOVED: Int = 2
    const val FIXED: Int = 3

    const val COUNT: Int = 4

    const val LB_RAISED_BIT: Int = 1 shl LB_RAISED
    const val UB_LOWERED_BIT: Int = 1 shl UB_LOWERED
    const val VALUE_REMOVED_BIT: Int = 1 shl VALUE_REMOVED
    const val FIXED_BIT: Int = 1 shl FIXED

    // Also the slot index into the watcher table.
    fun pack(intVar: Int, kind: Int): Int = intVar * COUNT + kind

    fun intVarOf(packed: Int): Int = packed / COUNT

    fun kindOf(packed: Int): Int = packed % COUNT

    // For a propagator that reads only each variable's bounds: it wakes on bound moves but not on interior carves
    // it could not act on. Duplicate ids subscribe once.
    fun boundEventWatches(vars: IntArray): IntArray = watches(vars, 0, 2)

    // For a propagator that acts only on fixed variables: it wakes only when a variable becomes fixed.
    fun fixedEventWatches(vars: IntArray): IntArray = watches(vars, FIXED, FIXED + 1)

    fun allEventWatches(vars: IntArray): IntArray = watches(vars, 0, COUNT)

    // The bound kinds are the first two slots of each variable's event block.
    private fun watches(vars: IntArray, fromKind: Int, toKind: Int): IntArray {
        if (vars.isEmpty()) return emptyIntArray()
        val kinds = toKind - fromKind
        val small = vars.size <= 8
        if (small || strictlyIncreasing(vars)) {
            val out = IntArray(vars.size * kinds)
            var w = 0
            for (i in vars.indices) {
                if (small && seenEarlier(vars, i)) continue
                val v = vars[i]
                for (kind in fromKind until toKind) out[w++] = pack(v, kind)
            }
            return if (w == out.size) out else out.copyOf(w)
        }
        val distinct = IntHashSet(minOf(vars.size, 1024))
        for (v in vars) distinct.add(v)
        val out = IntArray(distinct.size * kinds)
        var w = 0
        distinct.forEach { v ->
            for (kind in fromKind until toKind) out[w++] = pack(v, kind)
        }
        return out
    }

    private fun seenEarlier(vars: IntArray, i: Int): Boolean {
        for (j in 0 until i) if (vars[j] == vars[i]) return true
        return false
    }

    private fun strictlyIncreasing(vars: IntArray): Boolean {
        for (i in 1 until vars.size) if (vars[i - 1] >= vars[i]) return false
        return true
    }
}
