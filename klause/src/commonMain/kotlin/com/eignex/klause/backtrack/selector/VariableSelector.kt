package com.eignex.klause.backtrack.selector

import com.eignex.klause.backtrack.TieredVariableSelector
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.solver.search.VariableBranching
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

/**
 * [VariableBranching] over finite domains, plus the hooks only that substrate delivers: a witness at a
 * solution, the reason set at a conflict, and the singletons a fixpoint forced. Heuristics that need none
 * of them are written against [com.eignex.klause.solver.search.BranchingState] and bound via [asSelector].
 */
interface VariableSelector : VariableBranching<PropagationSession> {
    /** Pick the next variable to branch on, or null when none still needs a decision. */
    @Suppress("PARAMETER_NAME_CHANGED_ON_OVERRIDE")
    override fun pick(session: PropagationSession, rng: Random): VarRef?

    /** A fresh, unshared instance for one solve; stateless selectors return this. */
    override fun fresh(): VariableSelector

    /**
     * Observation hook called once when this fresh selector is attached to its native session, before
     * search and LP branch proposals. The session may still await root initialization; this hook must
     * not mutate it.
     */
    fun onSessionCreated(session: PropagationSession) {}

    /** Called once per solution the search reaches. */
    fun onSolution(snapshot: Sample) {}

    /**
     * Conflict notification with the reason set the propagation engine assembled; [varRef] is the decision
     * that triggered it. Defaults to the variable-only [onConflict].
     */
    fun onConflict(varRef: VarRef, unsat: PropagationResult.Unsat) {
        onConflict(varRef)
    }

    /** Called after every successful propagation step with the variables it forced into singletons. */
    fun onPropagation(implied: PropagationResult.Implied) {}
}

internal interface SelectorConfigKeyed {
    fun configKey(): Any
}

internal interface SelectorNeeds {
    val needsConflictFactors: Boolean get() = false
    val needsPropagationImplied: Boolean get() = false
}

internal interface PrimitiveUnassignSelector {
    fun onUnassignBool(varId: Int)
    fun onUnassignInt(varId: Int)
}

internal fun VariableSelector.primitiveUnassignOrNull(): PrimitiveUnassignSelector? = when (this) {
    is PrimitiveUnassignSelector -> this
    is Chb -> object : PrimitiveUnassignSelector {
        override fun onUnassignBool(varId: Int) = this@primitiveUnassignOrNull.onUnassignBool(varId)
        override fun onUnassignInt(varId: Int) = this@primitiveUnassignOrNull.onUnassignInt(varId)
    }
    is LastConflict -> object : PrimitiveUnassignSelector {
        override fun onUnassignBool(varId: Int) = this@primitiveUnassignOrNull.onUnassignBool(varId)
        override fun onUnassignInt(varId: Int) = this@primitiveUnassignOrNull.onUnassignInt(varId)
    }
    else -> null
}

internal fun VariableSelector.needsConflictFactors(): Boolean = when (this) {
    is SelectorNeeds -> needsConflictFactors
    is LastConflict -> needsConflictFactors()
    is TieredVariableSelector -> fallback.needsConflictFactors()
    is DomWdeg -> true
    is Chb,
    is ActivityBasedSearch,
    is RegressionVariableSelector,
    SmallestDomain,
    LargestDomain,
    SmallestLowerBound,
    LargestUpperBound,
    DomainMaxRegret,
    InputOrder,
    RandomVariable,
    -> false
    else -> true
}

internal fun VariableSelector.needsPropagationImplied(): Boolean = when (this) {
    is SelectorNeeds -> needsPropagationImplied
    is LastConflict -> needsPropagationImplied()
    is TieredVariableSelector -> fallback.needsPropagationImplied()
    is Chb, is ActivityBasedSearch -> true
    is DomWdeg,
    is RegressionVariableSelector,
    SmallestDomain,
    LargestDomain,
    SmallestLowerBound,
    LargestUpperBound,
    DomainMaxRegret,
    InputOrder,
    RandomVariable,
    -> false
    else -> true
}

internal fun VariableSelector.configKey(): Any = when (this) {
    is Chb -> configKey()
    is LastConflict -> configKey()
    is SelectorConfigKeyed -> configKey()
    else -> this
}

internal fun ValueSelector.configKey(): Any = when (this) {
    is SolutionGuided -> configKey()
    is SelectorConfigKeyed -> configKey()
    else -> this
}

// `argmax key(v) / dom(v)` over a heap keyed on the undivided score, with ints stored at `numBool + v`.
// Assigned variables are dropped and restored by `onUnassign` on backtrack; only open variables popped during
// the scan are restored at the end of the pick.
internal fun pickByActivityWithDomDivider(
    heap: IndexedMaxHeap,
    session: PropagationSession,
    numBool: Int,
    numInt: Int,
    skip: IntArrayList,
): VarRef? {
    while (true) {
        skip.clear()
        var best: VarRef? = null
        var bestScore = Double.NEGATIVE_INFINITY
        while (heap.size > 0) {
            val topId = heap.peekMax()
            val activity = heap.keyOf(topId)
            // dom ≥ 2 when free, so activity / 2 bounds every remaining score.
            if (activity / 2.0 <= bestScore) break
            heap.extractMax()
            if (topId < numBool) {
                if (session.needsBoolDecision(topId)) {
                    skip.add(topId)
                    val score = activity / 2.0
                    if (score > bestScore) {
                        bestScore = score
                        best = VarRef.Bool(topId)
                        // Remaining heap entries have key ≤ activity and dom ≥ 2, so none can beat this score.
                        break
                    }
                }
            } else {
                val intId = topId - numBool
                if (session.needsIntDecision(intId)) {
                    skip.add(topId)
                    val dom = session.intDomain(intId).valueCount
                    val score = activity / dom.toDouble()
                    if (score > bestScore) {
                        bestScore = score
                        best = VarRef.IntVar(intId)
                    }
                }
            }
        }
        for (i in 0 until skip.size) heap.restore(skip[i])
        if (best != null || heap.size > 0) return best
        // Rescan before giving up so callers without an unassign listener still observe every open variable.
        var refilled = false
        for (v in 0 until numBool) {
            if (session.needsBoolDecision(v) && !heap.contains(v)) {
                heap.restore(v)
                refilled = true
            }
        }
        for (v in 0 until numInt) {
            val id = numBool + v
            if (session.needsIntDecision(v) && !heap.contains(id)) {
                heap.restore(id)
                refilled = true
            }
        }
        if (!refilled) return null
    }
}

internal fun restoreAllHeapIds(heap: IndexedMaxHeap, count: Int) {
    for (id in 0 until count) {
        if (!heap.contains(id)) heap.restore(id)
    }
}
