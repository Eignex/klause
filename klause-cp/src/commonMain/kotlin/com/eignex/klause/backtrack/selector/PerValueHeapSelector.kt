package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.BranchingState
import com.eignex.klause.solver.search.DecisionHeap
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

// Picks `argmax key(v) / dom(v)` from one Boolean and integer heap; the dom(v) divider applies at pick time.
@InternalKlauseApi
abstract class PerValueHeapSelector :
    VariableSelector,
    SelectorConfigKeyed,
    PrimitiveUnassignSelector {
    protected var tier: DecisionHeap? = null

    // Open integer slots kept out of [tier.heap] across picks to avoid repeated extract/restore heap churn.
    private val frontier = IntArrayList(16)
    private var frontierTier: DecisionHeap? = null
    private var frontierEpoch: Int = -1

    internal val frontierSize: Int get() = frontier.size

    // Per-pick scan accumulators reused across passes without allocating.
    private var bestSlot: Int = -1
    private var bestScore: Double = Double.NEGATIVE_INFINITY
    private var bestKey: Double = Double.NEGATIVE_INFINITY
    private var secondScore: Double = Double.NEGATIVE_INFINITY
    private var minFrontierKey: Double = Double.POSITIVE_INFINITY

    // The heap over the session's current variables, built on first use and retained in [tier].
    protected abstract fun tierFor(session: PropagationSession): DecisionHeap

    final override val tracksUnassign: Boolean get() = true

    final override fun pick(session: PropagationSession, rng: Random): VarRef? {
        val tier = tierFor(session)
        val state = session.branchingState
        tier.adopt(state)
        if (frontierTier !== tier || frontierEpoch != tier.restoreEpoch) {
            frontier.clear()
            frontierTier = tier
            frontierEpoch = tier.restoreEpoch
        }
        val heap = tier.heap
        while (true) {
            bestSlot = -1
            bestScore = Double.NEGATIVE_INFINITY
            bestKey = Double.NEGATIVE_INFINITY
            secondScore = Double.NEGATIVE_INFINITY
            minFrontierKey = Double.POSITIVE_INFINITY
            if (frontier.size > 0) scanFrontier(session, tier, state)
            scanHeap(session, tier, state)
            if (frontier.size > 0 && secondScore > Double.NEGATIVE_INFINITY && minFrontierKey / 2.0 < secondScore) {
                evictColdFrontier(heap)
            }
            if (bestSlot >= 0) return tier.variableAt(bestSlot)
            if (heap.size > 0) return null
            // Rescan before giving up so callers without an unassign listener still observe every open variable.
            if (!tier.refill(state)) return null
        }
    }

    private fun scanFrontier(session: PropagationSession, tier: DecisionHeap, state: BranchingState) {
        val heap = tier.heap
        val boolCount = tier.boolCount
        var write = 0
        for (i in 0 until frontier.size) {
            val slot = frontier[i]
            val varId = slot - boolCount
            if (heap.contains(slot) || !state.needsIntDecision(varId)) continue
            val key = heap.keyOf(slot)
            recordCandidate(slot, key, key / session.intDomain(varId).valueCount.toDouble())
            frontier[write++] = slot
        }
        frontier.truncateTo(write)
    }

    private fun scanHeap(session: PropagationSession, tier: DecisionHeap, state: BranchingState) {
        val heap = tier.heap
        val boolCount = tier.boolCount
        while (heap.size > 0) {
            val slot = heap.peekMax()
            val key = heap.keyOf(slot)
            val upper = key / 2.0
            // dom ≥ 2 when free, so key / 2 bounds every remaining score.
            if (upper < bestScore || (upper == bestScore && key < bestKey)) break
            if (slot < boolCount) {
                if (!tier.isOpen(slot, state)) {
                    heap.extractMax()
                    continue
                }
                // An open Boolean has dom == 2, so key / 2 beats every remaining heap entry.
                if (bestScore > secondScore) secondScore = bestScore
                bestScore = upper
                bestKey = key
                bestSlot = slot
                break
            }
            heap.extractMax()
            val varId = slot - boolCount
            if (!state.needsIntDecision(varId)) continue
            frontier.add(slot)
            recordCandidate(slot, key, key / session.intDomain(varId).valueCount.toDouble())
        }
    }

    private fun evictColdFrontier(heap: IndexedMaxHeap) {
        var write = 0
        for (i in 0 until frontier.size) {
            val slot = frontier[i]
            if (heap.keyOf(slot) / 2.0 < secondScore) heap.restore(slot) else frontier[write++] = slot
        }
        frontier.truncateTo(write)
    }

    private fun recordCandidate(slot: Int, key: Double, score: Double) {
        if (key < minFrontierKey) minFrontierKey = key
        val better = bestSlot < 0 ||
            score > bestScore ||
            (score == bestScore && (key > bestKey || (key == bestKey && slot < bestSlot)))
        if (better) {
            if (bestScore > secondScore) secondScore = bestScore
            bestScore = score
            bestKey = key
            bestSlot = slot
        } else if (score > secondScore) {
            secondScore = score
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
