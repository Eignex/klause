package com.eignex.klause.propagation

import com.eignex.klause.solver.search.ReclamationPreparation
import com.eignex.klause.util.StopPolling

internal fun PropagationSession.compactLearnedClauses(
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    polling: StopPolling? = null,
    keep: (learnedIndex: Int, lbd: Int) -> Boolean,
): Boolean {
    val before = learnedClauseCount
    val published = explanationState.forgetLearnedClauses(maxWork, maxScratchBytes,
        cancelled = cleanupCancellation(cancelled, polling), keep = keep)
    if (learnedClauseCount != before) recordLearnedRetirement()
    return published
}

// A store whose retired slots outnumber its live rows, at a quiescent session root. Compaction there frees
// at least half the slots, so funding it whole costs work in proportion to the slots it frees plus one pass over
// the model's watch lists and reasons, and that pass recurs only after as many retirements as there are live rows.
internal val PropagationSession.learnedCompactionDue: Boolean
    get() {
        val state = retainedState ?: return false
        if (decisionLevel != 0 || fixpointCancelled || inprocessingRootPending ||
            state.rootFixpointPending || state.pendingFiniteMutation != null
        ) {
            return false
        }
        val rows = state.learnedPolicy
        if (rows.retiredCount <= rows.activeCount) return false
        val native = state.nativeEngine
        if (native != null) return !rows.capRanking.hasPending && native.isQuiescentAtRoot
        return !state.factorQueue.pending && state.dirtyBools.isEmpty() && state.dirtyInts.isEmpty() &&
            state.atoms.dirtyFactors.isEmpty()
    }

internal fun PropagationSession.pbRowsOverCap(cap: Int): Boolean {
    val s = retainedState ?: return false
    return s.nativeEngine?.pbOverCap(cap) == true || s.generalPbRows?.overCap(cap) == true
}

internal fun PropagationSession.reducePbRows(
    cap: Int,
    tiered: Boolean,
    glueThreshold: Int,
    midThreshold: Int,
    retiredPerMille: Int = 0,
): Int {
    val state = retainedState ?: return 0
    if (fixpointCancelled || inprocessingRootPending) return 0
    val retired = state.nativeEngine?.reducePb(cap, tiered, glueThreshold, midThreshold, retiredPerMille)
        ?: state.generalPbRows?.reduce(cap, tiered, glueThreshold, midThreshold) ?: 0
    if (retired > 0) recordLearnedRetirement()
    return retired
}

private val PropagationSession.canRetireAtRoot: Boolean
    get() = decisionLevel == 0 && !fixpointCancelled && !isUnsatAtRoot && !inprocessingRootPending

internal fun PropagationSession.queueLearnedRetirement(
    index: Int,
    expectedGeneration: Long,
    maxWork: Long,
    maxScratchBytes: Long,
    maxRetainedBytes: Long,
    cancelled: () -> Boolean,
): LearnedRetirementResult {
    require(maxWork >= 0L && maxScratchBytes >= 0L && maxRetainedBytes >= 0L)
    val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased)
    if (!canRetireAtRoot) {
        return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
    }
    val budget = selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled)
    return owner.selectedRetirements.capture(index, expectedGeneration, budget, maxRetainedBytes,
        owner::validateSelectedLearnedRetirement, owner::learnedAdmissionKey)
}

internal fun PropagationSession.authorizeLearnedRetirement(
    handle: LearnedRetirementHandle,
    publicationComplete: Boolean,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
): LearnedRetirementResult {
    val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased, handle)
    if (!publicationComplete || !canRetireAtRoot) {
        return LearnedRetirementResult(LearnedRetirementStatus.Deferred, handle)
    }
    return owner.selectedRetirements.authorize(handle,
        selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled))
}

internal fun PropagationSession.cancelLearnedRetirement(
    handle: LearnedRetirementHandle,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
): LearnedRetirementResult {
    val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased, handle)
    return owner.selectedRetirements.cancel(handle,
        selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled))
}

internal fun PropagationSession.acknowledgeLearnedRetirement(
    handle: LearnedRetirementHandle,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
): LearnedRetirementResult {
    val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased, handle)
    return owner.selectedRetirements.acknowledge(handle,
        selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled))
}

internal fun PropagationSession.advanceLearnedRetirements(
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    publicationPending: Boolean,
): LearnedRetirementResult {
    val owner = retainedState ?: return LearnedRetirementResult(LearnedRetirementStatus.ScopeReleased)
    if (publicationPending || !canRetireAtRoot) {
        return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
    }
    val result = owner.selectedRetirements.advance(
        selectedRetirementBudget(owner, maxWork, maxScratchBytes, cancelled), owner::retireSelectedLearnedClause)
    if (result.status == LearnedRetirementStatus.Retired) recordLearnedRetirement()
    return result
}

private fun PropagationSession.selectedRetirementBudget(
    owner: PropagationState,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
): ReclamationPreparation {
    require(maxWork >= 0L && maxScratchBytes >= 0L)
    return ReclamationPreparation(maxWork, maxScratchBytes, cleanupCancellation(cancelled)) { owner.work += it }
}

// Sweeping preserves handles, so it is safe at any decision level.
internal fun PropagationSession.sweepRetiredLearned(
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    polling: StopPolling? = null,
): LearnedSweep {
    val owner = retainedState ?: return LearnedSweep.Done
    if (owner.nativeEngine != null || fixpointCancelled || inprocessingRootPending) return LearnedSweep.Stalled
    val budget = ReclamationPreparation(maxWork, maxScratchBytes, cleanupCancellation(cancelled, polling)) {
        owner.work += it
    }
    return when {
        owner.sweepRetiredLearnedMemory(budget) -> LearnedSweep.Done
        budget.progressed -> LearnedSweep.Advanced
        else -> LearnedSweep.Stalled
    }
}

internal fun PropagationSession.maintainCapWindow(
    cap: Int,
    maxWork: Long,
    maxScratchBytes: Long,
    cancelled: () -> Boolean,
    canDrop: (Int) -> Boolean = { true },
    polling: StopPolling? = null,
    references: LearnedReferenceScope? = null,
    retiredPerMille: Int = 0,
    keep: (Int) -> Boolean,
): Int {
    // The general policy protects every row a current or saved reason names, at any level; native protection
    // covers root reasons only.
    val state = retainedState ?: return 0
    if ((decisionLevel != 0 && state.nativeEngine != null) || fixpointCancelled ||
        isUnsatAtRoot || inprocessingRootPending
    ) return 0
    val polled = cleanupCancellation(cancelled, polling)
    val retired = state.nativeEngine?.maintainCapWindow(cap, maxWork, maxScratchBytes, polled, canDrop, keep,
        retiredPerMille) ?: state.maintainGeneralCapWindow(cap, maxWork, maxScratchBytes, polled,
        canDrop, keep, references, retiredPerMille)
    if (retired > 0) recordLearnedRetirement()
    return retired
}
