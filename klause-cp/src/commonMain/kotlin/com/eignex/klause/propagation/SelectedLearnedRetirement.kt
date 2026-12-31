package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedRowStage
import com.eignex.klause.solver.search.ReclamationPreparation

internal fun PropagationState.learnedAdmissionKey(index: Int): Long = learnedPolicy.admissionKeyOf(index)

internal fun PropagationState.validateSelectedLearnedRetirement(index: Int): LearnedRetirementStatus? {
    val rows = learnedPolicy
    if (index !in 0 until rows.size || rows.retiredOf(index)) return LearnedRetirementStatus.StaleSelection
    val selectable = nativeEngine != null ||
        (learned.store[index] === FlatLearnedClausePropagator && learned.hasStage(index, LearnedRowStage.PURE_BOOL))
    return if (rows.permanentOf(index) || !selectable) LearnedRetirementStatus.Unsupported else null
}

internal fun PropagationState.retireSelectedLearnedClause(
    index: Int,
    budget: ReclamationPreparation,
): LearnedRetirementResult {
    nativeEngine?.let { return it.retireSelectedLearnedClause(index, budget) }
    return retireSelectedGeneralClause(index, budget)
}

private fun PropagationState.retireSelectedGeneralClause(
    index: Int,
    budget: ReclamationPreparation,
): LearnedRetirementResult {
    if (pendingFiniteMutation != null || rootFixpointPending || runCancelled) {
        return LearnedRetirementResult(LearnedRetirementStatus.Deferred)
    }
    if (index !in 0 until learned.size) return LearnedRetirementResult(LearnedRetirementStatus.AlreadyGone,
        payloadReleased = true, physicalReleased = true)
    if (learned.retiredOf(index)) return LearnedRetirementResult(LearnedRetirementStatus.AlreadyGone,
        payloadReleased = true)
    budget.visit(8L)
    val prop = learned.store[index]
    val length = when {
        prop === FlatLearnedClausePropagator -> generalLearnedClauses?.literalCountOf(index) ?: 0
        else -> return LearnedRetirementResult(LearnedRetirementStatus.Unsupported)
    }
    if (!learned.hasStage(index, LearnedRowStage.PURE_BOOL)) {
        return LearnedRetirementResult(LearnedRetirementStatus.Unsupported)
    }
    if (learned.permanentOf(index) || length <= 1 || learned.boolReasonsOf(index) > 0 ||
        learned.hasStage(index, LearnedRowStage.PENDING_ATTACH or LearnedRowStage.RECHECK_QUEUED) ||
        !learned.hasStage(index, LearnedRowStage.ASSERTED)
    ) return LearnedRetirementResult(LearnedRetirementStatus.ProtectedFloor)
    budget.fund(32L)
    retireLearnedRow(index)
    learned.capRanking.invalidateRetiredHandles()
    return LearnedRetirementResult(LearnedRetirementStatus.Retired, payloadReleased = true)
}
