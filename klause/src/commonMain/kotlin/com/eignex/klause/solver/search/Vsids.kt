package com.eignex.klause.solver.search

import com.eignex.util.collections.IndexedMaxHeap
import kotlin.random.Random

/**
 * Variable State Independent Decaying Sum (Moskewicz, Madigan, Zhao, Zhang and Malik, "Chaff:
 * Engineering an Efficient SAT Solver", DAC 2001, https://doi.org/10.1145/378239.379017). The
 * activity counter for each variable is bumped on every conflict the variable is implicated
 * in, with the bump amount `increment` growing geometrically so recent conflicts dominate.
 * Equivalent to multiplicative decay of every prior activity by [decay] per conflict, but only the
 * increment is mutated. Rescales when `increment` passes `rescaleThreshold`.
 *
 * Picks the unpinned variable with the highest activity. Ties follow the heap order. Activities persist
 * across [onRestart] and across dynamic Boolean growth when no integer variables are present. Lower
 * [decay] follows recent conflicts more aggressively.
 */
class Vsids(
    private val decay: Double = 0.95,
    private val rescaleThreshold: Double = 1e100,
) : VariableBranching<BranchingState> {
    private var priorityBoolCutoff: Int = Int.MAX_VALUE
    private var tiered: Boolean = false

    override fun fresh(): Vsids = if (tiered) {
        tiered(priorityBoolCutoff, decay, rescaleThreshold)
    } else {
        Vsids(decay, rescaleThreshold)
    }

    internal fun configKey(): Any = if (!tiered) {
        listOf("Vsids", decay.toBits(), rescaleThreshold.toBits())
    } else {
        listOf("Vsids", decay.toBits(), rescaleThreshold.toBits(), priorityBoolCutoff)
    }

    init {
        require(decay in 0.5..0.999) { "VSIDS decay must be in 0.5..0.999, got $decay" }
    }

    private var increment: Double = 1.0

    // Primary heap holds tier-0 variables: all variables when single-tier, or Boolean ids < priorityBoolCutoff
    // when tiered. Secondary heap holds tier-1 variables (Boolean ids >= priorityBoolCutoff followed by ints).
    private var primaryHeap: IndexedMaxHeap? = null
    private var secondaryHeap: IndexedMaxHeap? = null
    private var primaryCapacity: Int = 0
    private var secondaryCapacity: Int = 0
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0
    private var primaryCountCached: Int = 0

    // A solve that ends on a leaf or timeout leaves the heap partial, so a pick against a new state
    // re-offers every removed var with its stored activity.
    private var lastState: BranchingState? = null

    private fun isTiered(numBool: Int, numInt: Int): Boolean =
        tiered && (priorityBoolCutoff < numBool || numInt > 0)

    private fun ensureSized(state: BranchingState) {
        val numBool = state.numBoolVars
        val numInt = state.numIntVars
        if (primaryHeap != null && numBoolCached == numBool && numIntCached == numInt) return

        val oldPrimary = primaryHeap
        val oldSecondary = secondaryHeap
        val oldBool = numBoolCached
        val oldPrimaryCount = primaryCountCached
        val canPreserveBoolActivities = oldPrimary != null && numInt == 0 && numIntCached == 0 && numBool > oldBool

        if (!isTiered(numBool, numInt)) {
            if (canPreserveBoolActivities && oldSecondary == null && numBool <= primaryCapacity) {
                for (v in oldBool until numBool) oldPrimary.insert(v, 0.0)
            } else if (canPreserveBoolActivities) {
                val cap = maxOf(numBool, primaryCapacity * 2 + DYNAMIC_BOOL_GROWTH_SLACK)
                val next = IndexedMaxHeap(cap)
                copyPreservedBoolRange(oldPrimary, oldSecondary, 0, oldBool, oldPrimaryCount, next, 0)
                for (v in oldBool until numBool) next.insert(v, 0.0)
                primaryHeap = next
                primaryCapacity = cap
            } else {
                val cap = numBool + numInt
                primaryHeap = IndexedMaxHeap.fullWithZeroKeys(cap)
                primaryCapacity = cap
            }
            secondaryHeap = null
            secondaryCapacity = 0
            primaryCountCached = numBool
        } else {
            val primaryCount = minOf(priorityBoolCutoff, numBool)
            val secondaryBoolCount = numBool - primaryCount
            val nextPrimary = if (canPreserveBoolActivities && oldPrimaryCount == primaryCount) {
                oldPrimary
            } else if (canPreserveBoolActivities && oldSecondary == null && primaryCount <= primaryCapacity) {
                for (v in oldBool until primaryCount) oldPrimary.insert(v, 0.0)
                oldPrimary
            } else if (canPreserveBoolActivities) {
                val freshPrimary = IndexedMaxHeap(primaryCount)
                val copyEnd = minOf(oldBool, primaryCount)
                copyPreservedBoolRange(oldPrimary, oldSecondary, 0, copyEnd, oldPrimaryCount, freshPrimary, 0)
                for (v in copyEnd until primaryCount) freshPrimary.insert(v, 0.0)
                primaryCapacity = primaryCount
                freshPrimary
            } else {
                primaryCapacity = primaryCount
                IndexedMaxHeap.fullWithZeroKeys(primaryCount)
            }
            val oldSecBools = (oldBool - primaryCount).coerceAtLeast(0)
            val nextSecondary = if (canPreserveBoolActivities && oldSecondary != null &&
                secondaryBoolCount <= secondaryCapacity
            ) {
                for (slot in oldSecBools until secondaryBoolCount) oldSecondary.insert(slot, 0.0)
                oldSecondary
            } else if (canPreserveBoolActivities) {
                val cap = maxOf(secondaryBoolCount, secondaryCapacity * 2 + DYNAMIC_BOOL_GROWTH_SLACK)
                val freshSecondary = IndexedMaxHeap(cap)
                if (oldSecBools > 0) {
                    copyPreservedBoolRange(
                        oldPrimary,
                        oldSecondary,
                        primaryCount,
                        oldBool,
                        oldPrimaryCount,
                        freshSecondary,
                        0,
                    )
                }
                for (slot in oldSecBools until secondaryBoolCount) freshSecondary.insert(slot, 0.0)
                secondaryCapacity = cap
                freshSecondary
            } else {
                val cap = secondaryBoolCount + numInt
                secondaryCapacity = cap
                IndexedMaxHeap.fullWithZeroKeys(cap)
            }
            primaryHeap = nextPrimary
            secondaryHeap = nextSecondary
            primaryCountCached = primaryCount
        }
        numBoolCached = numBool
        numIntCached = numInt
        if (!canPreserveBoolActivities) lastState = state
    }

    private fun copyPreservedBoolRange(
        oldPrimary: IndexedMaxHeap,
        oldSecondary: IndexedMaxHeap?,
        startVar: Int,
        endVar: Int,
        oldPrimaryCount: Int,
        target: IndexedMaxHeap,
        targetOffset: Int,
    ) {
        for (v in startVar until endVar) {
            val slot = targetOffset + (v - startVar)
            val present: Boolean
            val k: Double
            if (v < oldPrimaryCount) {
                present = oldPrimary.contains(v)
                k = oldPrimary.keyOf(v)
            } else {
                val oldSlot = v - oldPrimaryCount
                present = oldSecondary?.contains(oldSlot) == true
                k = oldSecondary?.keyOf(oldSlot) ?: 0.0
            }
            if (present) {
                target.insert(slot, k)
            } else if (k > 0.0) {
                target.updateKey(slot, k)
            }
        }
    }

    override val tracksUnassign: Boolean get() = true

    override fun pick(state: BranchingState, rng: Random): VarRef? {
        ensureSized(state)
        val primary = checkNotNull(primaryHeap)
        val secondary = secondaryHeap
        if (state !== lastState) {
            lastState = state
            if (secondary == null) {
                restoreAll(primary, numBoolCached + numIntCached)
            } else {
                restoreAll(primary, primaryCountCached)
                restoreAll(secondary, (numBoolCached - primaryCountCached) + numIntCached)
            }
        }
        if (secondary == null) {
            return pickSingleTier(primary, state)
        }
        pickPrimaryTier(primary, state)?.let { return it }
        return pickSecondaryTier(secondary, state)
    }

    private fun restoreAll(heap: IndexedMaxHeap, count: Int) {
        for (id in 0 until count) {
            if (!heap.contains(id)) heap.restore(id)
        }
    }

    // Pinned ids are dropped, not restored: onUnassign re-inserts every variable a backtrack frees.
    // A picked int var is restored because its branch may only narrow the domain, and onUnassign
    // would never re-offer it.
    private fun pickSingleTier(h: IndexedMaxHeap, state: BranchingState): VarRef? {
        while (true) {
            while (h.size > 0) {
                val id = h.extractMax()
                if (id < numBoolCached) {
                    if (state.needsBoolDecision(id)) return VarRef.Bool(id)
                } else {
                    val intId = id - numBoolCached
                    if (state.needsIntDecision(intId)) {
                        h.restore(id)
                        return VarRef.IntVar(intId)
                    }
                }
            }
            // Rescan before giving up so null means nothing needs a decision.
            var refilled = false
            for (v in 0 until numBoolCached) {
                if (state.needsBoolDecision(v) && !h.contains(v)) {
                    h.restore(v)
                    refilled = true
                }
            }
            for (v in 0 until numIntCached) {
                if (state.needsIntDecision(v) && !h.contains(numBoolCached + v)) {
                    h.restore(numBoolCached + v)
                    refilled = true
                }
            }
            if (!refilled) return null
        }
    }

    private fun pickPrimaryTier(h: IndexedMaxHeap, state: BranchingState): VarRef? {
        val count = primaryCountCached
        while (true) {
            while (h.size > 0) {
                val id = h.extractMax()
                if (state.needsBoolDecision(id)) return VarRef.Bool(id)
            }
            var refilled = false
            for (v in 0 until count) {
                if (state.needsBoolDecision(v) && !h.contains(v)) {
                    h.restore(v)
                    refilled = true
                }
            }
            if (!refilled) return null
        }
    }

    private fun pickSecondaryTier(h: IndexedMaxHeap, state: BranchingState): VarRef? {
        val cutoff = primaryCountCached
        val secondaryBools = numBoolCached - cutoff
        while (true) {
            while (h.size > 0) {
                val slot = h.extractMax()
                if (slot < secondaryBools) {
                    val boolVar = cutoff + slot
                    if (state.needsBoolDecision(boolVar)) return VarRef.Bool(boolVar)
                } else {
                    val intId = slot - secondaryBools
                    if (state.needsIntDecision(intId)) {
                        h.restore(slot)
                        return VarRef.IntVar(intId)
                    }
                }
            }
            var refilled = false
            for (slot in 0 until secondaryBools) {
                if (state.needsBoolDecision(cutoff + slot) && !h.contains(slot)) {
                    h.restore(slot)
                    refilled = true
                }
            }
            for (v in 0 until numIntCached) {
                val slot = secondaryBools + v
                if (state.needsIntDecision(v) && !h.contains(slot)) {
                    h.restore(slot)
                    refilled = true
                }
            }
            if (!refilled) return null
        }
    }

    override fun onUnassign(varRef: VarRef) {
        when (varRef) {
            is VarRef.Bool -> onUnassignBool(varRef.varId)
            is VarRef.IntVar -> onUnassignInt(varRef.varId)
        }
    }

    internal fun onUnassignBool(varId: Int) {
        val primary = primaryHeap ?: return
        if (varId < 0 || varId >= numBoolCached) return
        val secondary = secondaryHeap
        if (secondary == null || varId < primaryCountCached) {
            if (!primary.contains(varId)) primary.restore(varId)
        } else {
            val slot = varId - primaryCountCached
            if (!secondary.contains(slot)) secondary.restore(slot)
        }
    }

    internal fun onUnassignInt(varId: Int) {
        val primary = primaryHeap ?: return
        if (varId < 0 || varId >= numIntCached) return
        val secondary = secondaryHeap
        if (secondary == null) {
            val id = numBoolCached + varId
            if (!primary.contains(id)) primary.restore(id)
        } else {
            val slot = (numBoolCached - primaryCountCached) + varId
            if (!secondary.contains(slot)) secondary.restore(slot)
        }
    }

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        val primary = primaryHeap ?: return
        val secondary = secondaryHeap
        // The failed decision is bumped too when the substrate did not already implicate it.
        for (b in conflict.bools) bumpBool(primary, secondary, b)
        for (i in conflict.ints) bumpInt(primary, secondary, i)
        when (varRef) {
            is VarRef.Bool -> if (varRef.varId !in conflict.bools) bumpBool(primary, secondary, varRef.varId)
            is VarRef.IntVar -> if (varRef.varId !in conflict.ints) bumpInt(primary, secondary, varRef.varId)
            null -> Unit
        }
        // Implicit multiplicative decay of every prior activity by `decay`, without touching the keys.
        increment /= decay
        if (increment > rescaleThreshold) rescaleAll(primary, secondary)
    }

    private fun bumpBool(primary: IndexedMaxHeap, secondary: IndexedMaxHeap?, v: Int) {
        if (v < 0 || v >= numBoolCached) return
        if (secondary == null || v < primaryCountCached) {
            primary.updateKey(v, primary.keyOf(v) + increment)
        } else {
            val slot = v - primaryCountCached
            secondary.updateKey(slot, secondary.keyOf(slot) + increment)
        }
    }

    private fun bumpInt(primary: IndexedMaxHeap, secondary: IndexedMaxHeap?, v: Int) {
        if (v < 0 || v >= numIntCached) return
        if (secondary == null) {
            val id = numBoolCached + v
            primary.updateKey(id, primary.keyOf(id) + increment)
        } else {
            val slot = (numBoolCached - primaryCountCached) + v
            secondary.updateKey(slot, secondary.keyOf(slot) + increment)
        }
    }

    // A uniform factor preserves heap order, so no resifting is needed.
    private fun rescaleAll(primary: IndexedMaxHeap, secondary: IndexedMaxHeap?) {
        val k = 1.0 / rescaleThreshold
        primary.scaleKeys(k)
        secondary?.scaleKeys(k)
        increment *= k
    }

    /** Factory helpers for constructing tiered [Vsids] heuristics. */
    companion object {
        /**
         * Create a two-tier VSIDS heuristic that decides Boolean variables below [priorityBoolCutoff]
         * before higher Boolean variables (such as dynamically registered theory atoms) and integers.
         */
        fun tiered(
            priorityBoolCutoff: Int,
            decay: Double = 0.95,
            rescaleThreshold: Double = 1e100,
        ): Vsids {
            require(priorityBoolCutoff >= 0) {
                "VSIDS priorityBoolCutoff must be non-negative, got $priorityBoolCutoff"
            }
            return Vsids(decay, rescaleThreshold).also {
                it.priorityBoolCutoff = priorityBoolCutoff
                it.tiered = true
            }
        }
    }
}
