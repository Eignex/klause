package com.eignex.klause.factor.circuit.internals

import com.eignex.klause.propagation.PropagationState
import com.eignex.util.collections.IntArrayList

internal open class CpGate {
    var started: Boolean = false
}

// True when the gate already fired and no subscribed variable changed since, so the caller is at a fixpoint.
internal fun PropagationState.cpGateShouldSkip(factorId: Int): Boolean {
    val gate = (refPayload[factorId] as? CpGate) ?: run {
        val fresh = CpGate()
        refPayload[factorId] = fresh
        fresh
    }
    val dirty = drainIntEventDirtyVars(factorId)
    if (gate.started && dirty.isEmpty()) return true
    gate.started = true
    return false
}

internal class PredChain(val head: Int, val length: Int, val cycleDetected: Boolean)

// `pred(j) = i` iff `succ(i)` is fixed to `j`, -1 for none. A walk that loops back to its head or exceeds `n`
// steps reports a cycle.
internal fun walkPredChain(pred: IntArray, from: Int, n: Int): PredChain {
    var head = from
    var len = 1
    var cur = from
    while (true) {
        val prev = pred[cur]
        if (prev == -1) return PredChain(head, len, false)
        if (prev == head) return PredChain(head, len, true)
        head = prev
        len++
        cur = prev
        if (len > n) return PredChain(head, len, true)
    }
}

// Each propagator owns the exclusion explanation and any resulting failure record.
internal inline fun excludeClaimedSuccessors(
    state: PropagationState,
    succ: IntArray,
    claimed: IntArray,
    targets: IntArrayList = IntArrayList(),
    exclude: (variable: Int, target: Long, owner: Int, competitor: Int) -> Boolean,
): Boolean {
    targets.clear()
    for (target in claimed.indices) if (claimed[target] >= 0) targets.add(target)
    if (targets.isEmpty()) return true
    for (i in succ.indices) {
        val v = succ[i]
        if (state.intDomains[v].min == state.intDomains[v].max) continue
        for (k in 0 until targets.size) {
            val target = targets[k]
            val owner = claimed[target]
            if (owner == i || target.toLong() !in state.intDomains[v]) continue
            if (!exclude(v, target.toLong(), owner, i)) return false
        }
    }
    return true
}
