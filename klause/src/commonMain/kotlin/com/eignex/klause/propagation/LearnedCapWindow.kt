package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator

internal fun PropagationState.retiredLearnedFactor(factor: Int): Boolean =
    learned.retiredCount > 0 && !incremental && nativeEngine == null && factor >= baseFactorCount &&
        factor - baseFactorCount < learned.size && learned.retiredOf(factor - baseFactorCount)

internal fun PropagationState.maintainGeneralCapWindow(
    cap: Int,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    canDrop: (Int) -> Boolean,
    keep: (Int) -> Boolean,
    references: LearnedReferenceScope? = null,
): Int {
    learned.capCalls++
    if (incremental || nativeEngine != null || pendingFiniteMutation != null || rootFixpointPending || runCancelled) {
        learned.capBoundaryDefers++
        return 0
    }
    val budget = ReclamationPreparation(maxWork, maxScratchBytes, cancelled) {
        work += it
        learned.capWork += it
    }
    val retiredBefore = learned.retiredCount
    val completed = try {
        budget.visit(0L, 64L)
        // Permanent rows (model blockers, channeling clauses, the objective cutoff) never retire and sit outside the
        // cap; counting them would retire every reducible row once they outgrow it.
        learned.capRanking.advance(cap, 0, budget,
            generalCapPolicy(budget, canDrop, keep, references))
    } catch (_: ReclamationPreparation.Deferred) {
        // Completed row transactions retain their handles; each resumed row rechecks its current owners.
        false
    }
    if (!completed) learned.capPreparationDefers++
    return learned.retiredCount - retiredBefore
}

private fun PropagationState.generalCapPolicy(
    budget: ReclamationPreparation,
    mayDrop: (Int) -> Boolean,
    retain: (Int) -> Boolean,
    scope: LearnedReferenceScope?,
): LearnedCapPolicy = object : LearnedCapPolicy {
    override fun alive(index: Int): Boolean = !learned.retiredOf(index)
    private var references: BooleanArray? = null
    private var prepared = -1
    private var protected = false
    private fun retainedReason(index: Int): Boolean {
        if (learned.store[index, GeneralLearnedRows.STAGES] and 16 != 0) {
            return learned.store[index, GeneralLearnedRows.BOOL_REASONS] > 0 ||
                learned.store[index, GeneralLearnedRows.STAGES] and 4 != 0
        }
        val shared = scope?.references?.takeIf { it.size == learned.size }
        if (shared == null && references == null &&
            !budget.supports(learned.size.toLong(), learned.size.toLong())
        ) {
            return hasLearnedReason(baseFactorCount + index, budget)
        }
        val snapshot = shared ?: references ?: run {
            budget.visit(learned.size.toLong(), learned.size.toLong())
            BooleanArray(learned.size).also {
                collectLearnedReferences(it) { budget.visit() }
                references = it
                scope?.references = it
            }
        }
        return snapshot[index]
    }
    override fun lbd(index: Int): Int = learned.store[index, GeneralLearnedRows.LBD]
    override fun prepare(index: Int): Boolean {
        budget.visit(CAP_ROW_POLICY_WORK)
        protected = retainedReason(index)
        prepared = index
        return true
    }
    override fun keep(index: Int): Boolean {
        val retained = retain(index)
        val prop = learned.store[index]
        return retained || protected || (prop is ClausePropagator && prop.literals.size <= 1) ||
            learned.store[index, GeneralLearnedRows.STAGES] and 1 == 0
    }
    override fun visited() {
        learned.capVisits++
    }
    override fun retire(index: Int): Boolean {
        val prop = learned.store[index]
        val pinned = if (prepared == index) protected else retainedReason(index)
        if (!mayDrop(index) || pinned || (prop is ClausePropagator && prop.literals.size <= 1) ||
            learned.store[index, GeneralLearnedRows.STAGES] and 1 == 0
        ) {
            return false
        }
        budget.visit(if (prop is LearnedIntegerPropagator) 40L else 32L)
        budget.visit(0L)
        val kind = learnedKind(index)
        learned.retire(index, kind)
        if (prop is ClausePropagator) forgetDeferredClause(prop.literals)
        if (prop is LearnedIntegerPropagator) {
            val rows = checkNotNull(learned.integerRows)
            rows.unlink(prop)
            if (rows.isEmpty()) learned.integerRows = null
        }
        learned.store[index] = RetiredLearnedPropagator
        learned.store.setPayload(index, null)
        return true
    }
}

private fun PropagationState.hasLearnedReason(factor: Int, budget: ReclamationPreparation): Boolean {
    if (containsLearnedReason(boolReason, factor, budget) || containsLearnedReason(intMinReason, factor, budget) ||
        containsLearnedReason(intMaxReason, factor, budget)
    ) return true
    for (index in 0 until undo.size) {
        budget.visit()
        if (undo.tagAt(index) == 1) {
            budget.visit(2L)
            if (undo.minReason[index] == factor || undo.maxReason[index] == factor) return true
        }
    }
    budget.visit(2L)
    val stage = learned.store[factor - baseFactorCount, GeneralLearnedRows.STAGES]
    return stage and 4 != 0 && stage and 2 == 0
}

private fun containsLearnedReason(reasons: IntArray, factor: Int, budget: ReclamationPreparation): Boolean {
    for (reason in reasons) {
        budget.visit()
        if (reason == factor) return true
    }
    return false
}

// One reference snapshot shared by the cap windows a caller runs without propagating between them. The snapshot is
// exact while the trail stays put, and retiring an unreferenced row changes no other row's references.
internal class LearnedReferenceScope {
    internal var references: BooleanArray? = null
}
