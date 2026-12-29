package com.eignex.klause.solver.search

import kotlin.random.Random

/**
 * Variable State Independent Decaying Sum (Moskewicz, Madigan, Zhao, Zhang and Malik, "Chaff:
 * Engineering an Efficient SAT Solver", DAC 2001, https://doi.org/10.1145/378239.379017). The
 * activity counter for each variable is bumped on every conflict the variable is implicated
 * in, with the bump amount `increment` growing geometrically so recent conflicts dominate.
 * Equivalent to multiplicative decay of every prior activity by [decay] per conflict, but only the
 * increment is mutated. Rescales when `increment` passes `rescaleThreshold`.
 *
 * Picks the highest-activity open variable in the heap. Ties follow the heap order. In single-tier
 * search a Boolean pick abandoned at restart waits for an unassignment or heap refill. Activities persist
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

    // The first tier holds every variable, or when tiered only the Boolean ids below priorityBoolCutoff. The second
    // tier holds the rest.
    private var first: DecisionHeap? = null
    private var second: DecisionHeap? = null
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0

    private fun isTiered(numBool: Int, numInt: Int): Boolean =
        tiered && (priorityBoolCutoff < numBool || numInt > 0)

    internal fun ensureSized(state: BranchingState) {
        val numBool = state.numBoolVars
        val numInt = state.numIntVars
        val current = first
        if (current != null && numBoolCached == numBool && numIntCached == numInt) return

        val firstCount = if (isTiered(numBool, numInt)) minOf(priorityBoolCutoff, numBool) else numBool
        val secondCount = numBool - firstCount
        if (current != null && numInt == 0 && numIntCached == 0 && numBool > numBoolCached) {
            first = current.grownTo(firstCount)
            if (secondCount > 0) {
                second = (second ?: DecisionHeap.full(state, firstCount, 0, 0)).grownTo(secondCount)
            }
        } else if (isTiered(numBool, numInt)) {
            first = DecisionHeap.full(state, 0, firstCount, 0)
            second = DecisionHeap.full(state, firstCount, secondCount, numInt)
        } else {
            first = DecisionHeap.full(state, 0, numBool, numInt)
            second = null
        }
        numBoolCached = numBool
        numIntCached = numInt
    }

    override val tracksUnassign: Boolean get() = true

    override fun pick(state: BranchingState, rng: Random): VarRef? {
        ensureSized(state)
        val first = checkNotNull(first)
        val second = second
        first.adopt(state)
        if (second == null) return first.pick(state, keepBooleans = false)
        second.adopt(state)
        return first.pick(state, keepBooleans = false, allowRefill = false)
            ?: second.pick(state, keepBooleans = false, allowRefill = false)
            ?: first.pick(state, keepBooleans = false, allowRefill = true)
            ?: second.pick(state, keepBooleans = false, allowRefill = true)
    }

    override fun onRestart() {
        // Search can discard a proposed split at restart. Let the retracted trail compete first, except
        // when deferring a source Boolean could give a secondary atom priority over it.
        if (!tiered) first?.deferPendingPick()
    }

    override fun onUnassign(varRef: VarRef) {
        first?.offer(varRef)
        second?.offer(varRef)
    }

    internal fun onUnassignBool(varId: Int) {
        first?.offerBool(varId)
        second?.offerBool(varId)
    }

    internal fun onUnassignInt(varId: Int) {
        first?.offerInt(varId)
        second?.offerInt(varId)
    }

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        val first = first ?: return
        val second = second
        conflict.forEachImplicated(
            varRef,
            onBool = {
                first.raiseBool(it, increment)
                second?.raiseBool(it, increment)
            },
            onInt = {
                first.raiseInt(it, increment)
                second?.raiseInt(it, increment)
            },
        )
        // Implicit multiplicative decay of every prior activity by `decay`, without touching the keys.
        increment /= decay
        if (increment > rescaleThreshold) rescaleAll(first, second)
    }

    // A uniform factor preserves heap order, so no resifting is needed.
    private fun rescaleAll(first: DecisionHeap, second: DecisionHeap?) {
        val k = 1.0 / rescaleThreshold
        first.heap.scaleKeys(k)
        second?.heap?.scaleKeys(k)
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
