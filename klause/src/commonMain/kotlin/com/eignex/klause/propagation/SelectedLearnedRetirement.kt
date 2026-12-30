package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.ClausePropagator

internal fun PropagationState.learnedAdmissionKey(index: Int): Long =
    nativeEngine?.admissionKeyOf(index) ?: learned.store.admission(index)

internal fun PropagationState.validateSelectedLearnedRetirement(index: Int): LearnedRetirementStatus? {
    nativeEngine?.let {
        if (index !in 0 until it.count || it.retiredOf(index)) return LearnedRetirementStatus.StaleSelection
        return if (it.permanentOf(index)) LearnedRetirementStatus.Unsupported else null
    }
    if (index !in 0 until learned.size || learned.retiredOf(index)) return LearnedRetirementStatus.StaleSelection
    val prop = learned.store[index]
    return if (learned.store[index, GeneralLearnedRows.PERMANENT] == 1 ||
        (prop !is ClausePropagator && prop !== FlatLearnedClausePropagator) ||
        learned.store[index, GeneralLearnedRows.STAGES] and 16 == 0
    ) LearnedRetirementStatus.Unsupported else null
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
        prop is ClausePropagator -> prop.literals.size
        else -> return LearnedRetirementResult(LearnedRetirementStatus.Unsupported)
    }
    val stages = learned.store[index, GeneralLearnedRows.STAGES]
    if (stages and 16 == 0) {
        return LearnedRetirementResult(LearnedRetirementStatus.Unsupported)
    }
    if (learned.store[index, GeneralLearnedRows.PERMANENT] == 1 || length <= 1 ||
        learned.store[index, GeneralLearnedRows.BOOL_REASONS] > 0 ||
        stages and 4 != 0 ||
        stages and GeneralLearnedClauses.RECHECK_QUEUED_STAGE != 0 ||
        stages and 1 == 0
    ) return LearnedRetirementResult(LearnedRetirementStatus.ProtectedFloor)
    budget.fund(32L)
    retireLearnedRow(index)
    learned.capRanking.invalidateRetiredHandles()
    return LearnedRetirementResult(LearnedRetirementStatus.Retired, payloadReleased = true)
}
