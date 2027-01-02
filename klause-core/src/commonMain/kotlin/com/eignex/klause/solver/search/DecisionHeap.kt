package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.collections.IndexedMaxHeap

// The open decision variables of one search tier by score: the Boolean ids from [firstBool] up, then [intCount]
// integers. A pinned variable is dropped when it surfaces, and offered again once a backtrack frees it.
@InternalKlauseApi
class DecisionHeap(
    val heap: IndexedMaxHeap,
    private val firstBool: Int,
    boolCount: Int,
    private val intCount: Int,
    private var owner: BranchingState,
) {
    var boolCount: Int = boolCount
        private set

    // Most recently popped open Boolean when keepBooleans is false, so an uncommitted pick is restored before the
    // next pick without rescanning every slot.
    private var lastPickedBool: Int = -1

    var restoreEpoch: Int = 0
        private set

    // Upper bound on keys raised for absent integer slots since the last frontier scan cleared it.
    var maxRaisedIntKey: Double = Double.NEGATIVE_INFINITY

    fun holds(bools: Int, ints: Int): Boolean = boolCount == bools && intCount == ints

    fun slotOfBool(id: Int): Int = if (id in firstBool until firstBool + boolCount) id - firstBool else -1

    fun slotOfInt(id: Int): Int = if (id in 0 until intCount) boolCount + id else -1

    // A solve that ends on a leaf or timeout leaves the heap partial, so a new state gets every dropped variable
    // back with its stored score.
    fun adopt(state: BranchingState) {
        if (state === owner) return
        owner = state
        restoreAll()
    }

    fun deferPendingPick() {
        lastPickedBool = -1
    }

    fun restoreAll() {
        lastPickedBool = -1
        restoreEpoch++
        maxRaisedIntKey = Double.NEGATIVE_INFINITY
        for (slot in 0 until boolCount + intCount) heap.restore(slot)
    }

    fun offer(variable: VarRef) = when (variable) {
        is VarRef.Bool -> offerBool(variable.varId)
        is VarRef.IntVar -> offerInt(variable.varId)
    }

    fun offerBool(id: Int) = offerSlot(slotOfBool(id))

    fun offerInt(id: Int) = offerSlot(slotOfInt(id))

    private fun offerSlot(slot: Int) {
        if (slot < 0) return
        if (slot == lastPickedBool) lastPickedBool = -1
        heap.restore(slot)
    }

    fun raiseBool(id: Int, amount: Double) = raise(slotOfBool(id), amount)

    fun raiseInt(id: Int, amount: Double) {
        val slot = slotOfInt(id)
        if (slot < 0) return
        val updated = heap.keyOf(slot) + amount
        if (!heap.contains(slot) && updated > maxRaisedIntKey) maxRaisedIntKey = updated
        heap.updateKey(slot, updated)
    }

    fun scoreOfBool(id: Int): Double {
        val slot = slotOfBool(id)
        return if (slot >= 0) heap.keyOf(slot) else Double.NEGATIVE_INFINITY
    }

    fun scoreOfInt(id: Int): Double {
        val slot = slotOfInt(id)
        return if (slot >= 0) heap.keyOf(slot) else Double.NEGATIVE_INFINITY
    }

    private fun raise(slot: Int, amount: Double) {
        if (slot >= 0) heap.updateKey(slot, heap.keyOf(slot) + amount)
    }

    fun isOpen(slot: Int, state: BranchingState): Boolean =
        if (slot < boolCount) state.needsBoolDecision(firstBool + slot) else state.needsIntDecision(slot - boolCount)

    fun variableAt(slot: Int): VarRef =
        if (slot < boolCount) VarRef.Bool(firstBool + slot) else VarRef.IntVar(slot - boolCount)

    // The open variable with the highest score, or null when nothing in this tier needs a decision. A picked integer
    // stays in the heap, because its branch may only narrow the domain and no backtrack would offer it again.
    // A picked Boolean leaves it unless [keepBooleans]. With [allowRefill] false, an empty heap returns null without
    // rescanning every slot so multi-tier callers can skip drained tiers and refill only before reporting a leaf.
    fun pick(state: BranchingState, keepBooleans: Boolean, allowRefill: Boolean = true): VarRef? {
        val slot = pickSlot(state, keepBooleans, allowRefill)
        return if (slot < 0) null else variableAt(slot)
    }

    private fun pickSlot(state: BranchingState, keepBooleans: Boolean, allowRefill: Boolean): Int {
        val pending = lastPickedBool
        if (pending >= 0) {
            if (!heap.contains(pending) && state.needsBoolDecision(firstBool + pending)) {
                heap.restore(pending)
            }
            lastPickedBool = -1
        }
        do {
            while (heap.size > 0) {
                val slot = heap.extractMax()
                if (!isOpen(slot, state)) continue
                if (keepBooleans || slot >= boolCount) heap.restore(slot) else lastPickedBool = slot
                return slot
            }
        } while (allowRefill && refill(state))
        return -1
    }

    // Restores every open variable missing from the heap. A pick rescans this way before it reports none.
    fun refill(state: BranchingState): Boolean {
        val before = heap.size
        for (slot in 0 until boolCount + intCount) if (isOpen(slot, state)) heap.restore(slot)
        return heap.size > before
    }

    // This tier with [count] Booleans, the added ones at score zero. Requires a tier without integers.
    fun grownTo(count: Int): DecisionHeap {
        check(intCount == 0) { "a tier with integers cannot add Booleans" }
        val grown = if (count <= heap.capacity) this else copyWithCapacity(
            maxOf(count, heap.capacity * 2 + DYNAMIC_BOOL_GROWTH_SLACK),
        )
        for (slot in boolCount until count) grown.heap.insert(slot, 0.0)
        grown.boolCount = count
        return grown
    }

    private fun copyWithCapacity(capacity: Int): DecisionHeap {
        val copy = IndexedMaxHeap(capacity)
        for (slot in 0 until boolCount) {
            val score = heap.keyOf(slot)
            if (heap.contains(slot)) copy.insert(slot, score) else if (score > 0.0) copy.updateKey(slot, score)
        }
        return DecisionHeap(copy, firstBool, boolCount, 0, owner).also {
            it.lastPickedBool = lastPickedBool
        }
    }

    @InternalKlauseApi
    companion object {
        // A tier that holds every variable at score zero.
        fun full(state: BranchingState, firstBool: Int, boolCount: Int, intCount: Int): DecisionHeap = DecisionHeap(
            IndexedMaxHeap.fullWithZeroKeys(boolCount + intCount), firstBool, boolCount, intCount, state,
        )
    }
}

// Visits the variables of this conflict, and [decision] when the conflict does not already implicate it.
internal inline fun BranchingConflict.forEachImplicated(
    decision: VarRef?,
    onBool: (Int) -> Unit,
    onInt: (Int) -> Unit,
) {
    for (id in bools) onBool(id)
    for (id in ints) onInt(id)
    when (decision) {
        is VarRef.Bool -> if (decision.varId !in bools) onBool(decision.varId)
        is VarRef.IntVar -> if (decision.varId !in ints) onInt(decision.varId)
        null -> Unit
    }
}
