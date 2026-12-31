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

    // In pure-Boolean mode, [first] holds all Booleans (or tier-1 Booleans when tiered) and [second] holds tier-2
    // Booleans. When integers are present, [ints] keeps integer variables separate from Boolean heaps so active
    // integer conflict literals compare directly against the hottest open Boolean without being masked by an
    // integer variable's aggregate activity across distinct thresholds.
    private var first: DecisionHeap? = null
    private var second: DecisionHeap? = null
    private var ints: DecisionHeap? = null
    private var intLiterals: IntConflictLiteralPool? = null
    private var intLiteralsOwner: BranchingState? = null
    private var numBoolCached: Int = 0
    private var numIntCached: Int = 0

    private fun isTiered(numBool: Int, numInt: Int): Boolean =
        tiered && (priorityBoolCutoff < numBool || numInt > 0)

    internal fun ensureSized(state: BranchingState) {
        val numBool = state.numBoolVars
        val numInt = state.numIntVars
        val current = first
        if ((current != null || ints != null) && numBoolCached == numBool && numIntCached == numInt) return

        val firstCount = if (isTiered(numBool, numInt)) minOf(priorityBoolCutoff, numBool) else numBool
        val secondCount = numBool - firstCount
        if (current != null && numInt == 0 && numIntCached == 0 && numBool > numBoolCached) {
            first = current.grownTo(firstCount)
            if (secondCount > 0) {
                second = (second ?: DecisionHeap.full(state, firstCount, 0, 0)).grownTo(secondCount)
            }
        } else {
            first = if (firstCount > 0 || numInt == 0) DecisionHeap.full(state, 0, firstCount, 0) else null
            second = if (secondCount > 0) DecisionHeap.full(state, firstCount, secondCount, 0) else null
            ints = if (numInt > 0) DecisionHeap.full(state, 0, 0, numInt) else null
            intLiterals = null
            intLiteralsOwner = null
        }
        numBoolCached = numBool
        numIntCached = numInt
    }

    override val tracksUnassign: Boolean get() = true

    override fun pick(state: BranchingState, rng: Random): VarRef? {
        ensureSized(state)
        val first = first?.also { it.adopt(state) }
        val second = second?.also { it.adopt(state) }
        val ints = ints?.also { it.adopt(state) }
        return when {
            ints == null -> pickBoolOnly(state, checkNotNull(first), second)
            isTiered(numBoolCached, numIntCached) ->
                first?.pick(state, keepBooleans = false, allowRefill = false)
                    ?: pickHigherOf(state, second, ints, allowRefill = false)
                    ?: first?.pick(state, keepBooleans = false, allowRefill = true)
                    ?: pickHigherOf(state, second, ints, allowRefill = true)
            else ->
                pickHigherOf(state, first, ints, allowRefill = false)
                    ?: pickHigherOf(state, first, ints, allowRefill = true)
        }
    }

    private fun pickBoolOnly(state: BranchingState, primary: DecisionHeap, secondary: DecisionHeap?): VarRef? =
        if (secondary == null) {
            primary.pick(state, keepBooleans = false)
        } else {
            primary.pick(state, keepBooleans = false, allowRefill = false)
                ?: secondary.pick(state, keepBooleans = false, allowRefill = false)
                ?: primary.pick(state, keepBooleans = false, allowRefill = true)
                ?: secondary.pick(state, keepBooleans = false, allowRefill = true)
        }

    internal fun pickBool(state: BranchingState, rng: Random): Int {
        ensureSized(state)
        val first = first?.also { it.adopt(state) }
        val second = second?.also { it.adopt(state) }
        if (ints != null) {
            return when (val picked = pick(state, rng)) {
                null -> -1
                is VarRef.Bool -> picked.varId
                is VarRef.IntVar -> error("Boolean branching was offered integer variable ${picked.varId}")
            }
        }
        val primary = checkNotNull(first)
        if (second == null) return primary.pickBool(state, keepBooleans = false)
        var picked = primary.pickBool(state, keepBooleans = false, allowRefill = false)
        if (picked >= 0) return picked
        picked = second.pickBool(state, keepBooleans = false, allowRefill = false)
        if (picked >= 0) return picked
        picked = primary.pickBool(state, keepBooleans = false, allowRefill = true)
        if (picked >= 0) return picked
        return second.pickBool(state, keepBooleans = false, allowRefill = true)
    }

    private fun pickHigherOf(
        state: BranchingState,
        boolHeap: DecisionHeap?,
        intHeap: DecisionHeap,
        allowRefill: Boolean,
    ): VarRef? {
        val boolVar = boolHeap?.pick(state, keepBooleans = false, allowRefill = allowRefill) as? VarRef.Bool
        val intVar = intHeap.pick(state, keepBooleans = false, allowRefill = allowRefill) as? VarRef.IntVar
        return when {
            boolVar == null -> intVar
            intVar == null -> boolVar
            boolHeap.scoreOfBool(boolVar.varId) >= intHeap.scoreOfInt(intVar.varId) -> boolVar
            else -> {
                boolHeap.offerBool(boolVar.varId)
                intVar
            }
        }
    }

    // Picks either the highest-activity open integer conflict literal or the next open variable, writing the
    // choice into [out]. Returns null when every variable is decided.
    internal fun pickWithIntLiteral(
        state: BranchingState,
        rng: Random,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        ensureSized(state)
        val pool = intLiterals
        if (pool == null || pool.count == 0) return pick(state, rng)?.let(out::setVariable)
        val first = first?.also { it.adopt(state) }
        val second = second?.also { it.adopt(state) }
        ints?.adopt(state)
        adoptIntLiterals(state, pool)
        val useTiered = isTiered(numBoolCached, numIntCached)
        val primary = if (useTiered) first?.pick(state, keepBooleans = false, allowRefill = false) else null
        return if (primary != null) {
            out.setVariable(primary)
        } else {
            pickCompetingLiteralOrVar(state, rng, pool, if (useTiered) second else first, out, openPredicate)
        }
    }

    @Suppress("LongParameterList")
    private fun pickCompetingLiteralOrVar(
        state: BranchingState,
        rng: Random,
        pool: IntConflictLiteralPool,
        competingBoolHeap: DecisionHeap?,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): IntBranchChoice? {
        val litSlot = pool.peekBestOpen(openPredicate)
        if (litSlot < 0) return pick(state, rng)?.let(out::setVariable)
        val bestBool = competingBoolHeap?.pick(state, keepBooleans = false, allowRefill = false) as? VarRef.Bool
        if (bestBool != null) {
            if (competingBoolHeap.scoreOfBool(bestBool.varId) >= pool.scoreAt(litSlot)) {
                return out.setVariable(bestBool)
            }
            competingBoolHeap.offerBool(bestBool.varId)
        }
        return out.setIntLiteral(
            varId = pool.varIdAt(litSlot),
            isEq = pool.isEqAt(litSlot),
            threshold = pool.thresholdAt(litSlot),
            preferFirst = pool.preferFirstAt(litSlot),
        )
    }

    // Picks the highest-activity currently open conflict literal for a specific integer variable [varId], or
    // returns false when none is tracked or open.
    internal fun pickBestOpenIntLiteralForVar(
        state: BranchingState,
        varId: Int,
        out: IntBranchChoice,
        openPredicate: IntLiteralOpenPredicate,
    ): Boolean {
        ensureSized(state)
        val pool = intLiterals ?: return false
        if (pool.count == 0) return false
        adoptIntLiterals(state, pool)
        val slot = pool.bestOpenForVar(varId, openPredicate)
        if (slot < 0) return false
        out.setIntLiteral(
            varId = pool.varIdAt(slot),
            isEq = pool.isEqAt(slot),
            threshold = pool.thresholdAt(slot),
            preferFirst = pool.preferFirstAt(slot),
        )
        return true
    }

    private fun adoptIntLiterals(state: BranchingState, pool: IntConflictLiteralPool) {
        if (intLiteralsOwner === state) return
        intLiteralsOwner = state
        pool.restoreAll()
    }

    override fun onRestart() {
        // Search can discard a proposed split at restart. Let the retracted trail compete first, except
        // when deferring a source Boolean could give a secondary atom priority over it.
        if (!tiered) first?.deferPendingPick()
    }

    override fun onUnassign(varRef: VarRef) {
        when (varRef) {
            is VarRef.Bool -> onUnassignBool(varRef.varId)
            is VarRef.IntVar -> onUnassignInt(varRef.varId)
        }
    }

    internal fun onUnassignBool(varId: Int) {
        first?.offerBool(varId)
        second?.offerBool(varId)
    }

    internal fun onUnassignInt(varId: Int) {
        ints?.offerInt(varId)
        intLiterals?.onUnassignInt(varId)
    }

    internal fun onCommitIntLiteral(varId: Int, isEq: Boolean, threshold: Long, preferFirst: Boolean) {
        intLiterals?.onCommit(varId, isEq, threshold, preferFirst)
    }

    override fun onConflict(varRef: VarRef?, conflict: BranchingConflict) {
        onConflictWithIntLiterals(varRef, conflict, intLiteralBuffer = null)
    }

    internal fun onConflictWithIntLiterals(
        varRef: VarRef?,
        conflict: BranchingConflict,
        intLiteralBuffer: IntConflictLiteralBuffer?,
    ) {
        val first = first
        val second = second
        val ints = ints
        if (first == null && ints == null) return
        conflict.forEachImplicated(
            varRef,
            onBool = {
                first?.raiseBool(it, increment)
                second?.raiseBool(it, increment)
            },
            onInt = {
                ints?.raiseInt(it, increment)
            },
        )
        if (intLiteralBuffer != null && !intLiteralBuffer.isEmpty() && numIntCached > 0) {
            val pool = intLiterals ?: IntConflictLiteralPool(numIntCached).also { intLiterals = it }
            pool.beginConflict()
            val vars = intLiteralBuffer.vars
            val thresholds = intLiteralBuffer.thresholds
            val flags = intLiteralBuffer.flags
            for (i in 0 until intLiteralBuffer.size) {
                val f = flags[i]
                pool.bump(
                    varId = vars[i],
                    isEq = (f and INT_CONFLICT_LIT_EQ) != 0,
                    threshold = thresholds[i],
                    preferFirst = (f and INT_CONFLICT_LIT_PREFER_FIRST) != 0,
                    amount = increment,
                )
            }
        }
        // Implicit multiplicative decay of every prior activity by `decay`, without touching the keys.
        increment /= decay
        if (increment > rescaleThreshold) rescaleAll(first, second, ints)
    }

    // A uniform factor preserves heap order, so no resifting is needed.
    private fun rescaleAll(first: DecisionHeap?, second: DecisionHeap?, ints: DecisionHeap?) {
        val k = 1.0 / rescaleThreshold
        first?.heap?.scaleKeys(k)
        second?.heap?.scaleKeys(k)
        ints?.heap?.scaleKeys(k)
        intLiterals?.scaleKeys(k)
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
