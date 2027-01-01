package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.DecisionHeap
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

// Picks `argmax key(v) / dom(v)` from one Boolean and integer heap; the dom(v) divider applies at pick time.
@InternalKlauseApi
abstract class PerValueHeapSelector :
    VariableSelector,
    SelectorConfigKeyed,
    PrimitiveUnassignSelector {
    protected var tier: DecisionHeap? = null

    // The open variables one scan popped, restored at its end. Assigned ones stay out.
    private val skipped = IntArrayList(16)

    // The heap over the session's current variables, built on first use and retained in [tier].
    protected abstract fun tierFor(session: PropagationSession): DecisionHeap

    final override val tracksUnassign: Boolean get() = true

    final override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val tier = tierFor(session)
        val state = session.branchingState
        tier.adopt(state)
        val heap = tier.heap
        while (true) {
            skipped.clear()
            var bestSlot = -1
            var bestScore = Double.NEGATIVE_INFINITY
            while (heap.size > 0) {
                val slot = heap.peekMax()
                val key = heap.keyOf(slot)
                // dom ≥ 2 when free, so key / 2 bounds every remaining score.
                if (key / 2.0 <= bestScore) break
                heap.extractMax()
                if (!tier.isOpen(slot, state)) continue
                skipped.add(slot)
                val id = tier.intIdAt(slot)
                val dom = if (id >= 0) session.intDomain(id).valueCount else 2L
                val score = key / dom.toDouble()
                if (score > bestScore) {
                    bestScore = score
                    bestSlot = slot
                }
            }
            for (i in 0 until skipped.size) heap.restore(skipped[i])
            if (bestSlot >= 0) return tier.variableAt(bestSlot)
            // Rescan before giving up so callers without an unassign listener still observe every open variable.
            if (heap.size > 0 || !tier.refill(state)) return null
        }
    }

    final override fun onUnassign(varRef: VarRef) {
        tier?.offer(varRef)
    }

    final override fun onUnassignBool(varId: Int) {
        tier?.offerBool(varId)
    }

    final override fun onUnassignInt(varId: Int) {
        tier?.offerInt(varId)
    }
}
