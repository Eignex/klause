package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.util.collections.IntHashSet

internal fun PropagationState.retiredLearnedFactor(factor: Int): Boolean =
    learned.retiredCount > 0 && !incremental && nativeEngine == null && factor >= baseFactorCount &&
        learned.retiredBit(factor - baseFactorCount)

internal fun PropagationState.maintainGeneralCapWindow(
    cap: Int,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    canDrop: (Int) -> Boolean,
    keep: (Int) -> Boolean,
    references: LearnedReferenceScope? = null,
    retiredPerMille: Int = 0,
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
        // A shared snapshot is scanned once for all windows of its reduction, so it is funded whole: a trail longer
        // than one window would otherwise cost a reason scan per row.
        val scan = if (references == null) budget else wholeScan(maxScratchBytes, cancelled)
        val policy = generalCapPolicy(budget, scan, canDrop, keep, references)
        learned.capRanking.advance(cap, 0, budget, policy, retiredPerMille)
    } catch (_: ReclamationPreparation.Deferred) {
        // Completed row transactions retain their handles; each resumed row rechecks its current owners.
        false
    }
    if (!completed) learned.capPreparationDefers++
    return learned.retiredCount - retiredBefore
}

private fun PropagationState.wholeScan(maxScratchBytes: Long, cancelled: () -> Boolean) =
    ReclamationPreparation(Long.MAX_VALUE, maxScratchBytes, cancelled) {
        work += it
        learned.capWork += it
    }

private fun PropagationState.generalCapPolicy(
    budget: ReclamationPreparation,
    scan: ReclamationPreparation,
    mayDrop: (Int) -> Boolean,
    retain: (Int) -> Boolean,
    scope: LearnedReferenceScope?,
): LearnedCapPolicy = object : LearnedCapPolicy {
    override fun alive(index: Int): Boolean = !learned.retiredOf(index)
    private var references: LearnedReferences? = null
    private var unfunded = false
    private var prepared = -1
    private var protected = false
    private fun retainedReason(index: Int): Boolean {
        if (learned.store[index, GeneralLearnedRows.STAGES] and 16 != 0) {
            return learned.store[index, GeneralLearnedRows.BOOL_REASONS] > 0 ||
                learned.store[index, GeneralLearnedRows.STAGES] and 4 != 0
        }
        val shared = scope?.references?.takeIf { it.storeSize == learned.size }
        val scanWork = booleanReasons.scanWork + intMinReason.size + intMaxReason.size + undo.size * 3L +
            learned.pendingAttach.size
        if (unfunded || (shared == null && references == null && !scan.supports(scanWork, 0L))) {
            return hasLearnedReason(baseFactorCount + index, budget)
        }
        val snapshot = shared ?: references ?: run {
            // Sized by the trail and reason arrays rather than the store, so a store larger than one window's work
            // still gets a snapshot instead of a full reason scan per row. A window without the work left for the
            // whole scan defers before starting it.
            if (scanWork > scan.remainingWork) scan.visit(scanWork)
            val rows = IntHashSet()
            var funded = true
            forEachLearnedReference(learned.size, { scan.visit() }) {
                if (funded && rows.add(it) && !scan.tryVisit(0L, REFERENCE_SCRATCH_BYTES)) funded = false
            }
            // Scratch too small for the snapshot leaves this window on per-row checks, which need none.
            if (!funded) {
                unfunded = true
                return hasLearnedReason(baseFactorCount + index, budget)
            }
            LearnedReferences(learned.size, rows).also {
                references = it
                scope?.references = it
            }
        }
        return index in snapshot.rows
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
        if (prop is WatchedPseudoBooleanPropagator) generalPbRows?.retireFactor(baseFactorCount + index)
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
    internal var references: LearnedReferences? = null
}

internal class LearnedReferences(val storeSize: Int, val rows: IntHashSet)

private const val REFERENCE_SCRATCH_BYTES = 16L
