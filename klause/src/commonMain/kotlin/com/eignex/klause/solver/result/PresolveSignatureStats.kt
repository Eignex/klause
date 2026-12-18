package com.eignex.klause.solver.result

import com.eignex.klause.util.Sha256

internal fun presolveComponentSignatures(stats: PresolveStats): Map<String, String> {
    val effort = stats.effort
    if (stats.modelSignature == null && effort == null && stats.passes.isEmpty() &&
        stats.constraintsRemoved == 0 && !stats.infeasible && !stats.componentProofRefuted &&
        stats.lpHarvest == null
    ) {
        return emptyMap()
    }
    val out = LinkedHashMap<String, String>()
    stats.modelSignature?.let { out["presolvedModel"] = it }
    out["presolveOutcomes"] = outcomesSignature(stats)
    if (effort != null) {
        out["presolveCharges"] = chargesSignature(effort)
        for ((pass, invocations) in effort.invocations.groupBy { it.pass }.entries.sortedBy { it.key }) {
            out["presolve.pass.$pass"] = passSignature(pass, invocations)
        }
        for ((stage, observations) in effort.preparationStages.groupBy { it.stage.name }.entries.sortedBy { it.key }) {
            out["presolve.stage.$stage"] = stageSignature(stage, observations)
        }
    }
    return out
}

private fun outcomesSignature(stats: PresolveStats): String {
    val hasher = Sha256()
    hasher.updateString("klause-presolve-outcomes-v1")
    hasher.updateBoolean(stats.infeasible)
    hasher.updateBoolean(stats.componentProofRefuted)
    hasher.updateInt(stats.constraintsRemoved)
    hasher.updateInt(stats.passes.size)
    for (pass in stats.passes) hasher.updateString(pass)
    val lp = stats.lpHarvest
    hasher.updateBoolean(lp != null)
    if (lp != null) {
        hasher.updateBoolean(lp.skipped)
        hasher.updateBoolean(lp.rootInfeasible)
        hasher.updateInt(lp.boundsShaved)
        hasher.updateBoolean(lp.objectiveLbRaised)
        hasher.updateInt(lp.constraintsRemoved)
        hasher.updateInt(lp.equalitiesAdded)
        hasher.updateInt(lp.relaxationCols)
        hasher.updateInt(lp.relaxationRows)
        hasher.updateInt(lp.relaxationNnz)
    }
    val effort = stats.effort
    hasher.updateBoolean(effort != null)
    if (effort != null) {
        hasher.updateInt(effort.invocations.size)
        for (call in effort.invocations) {
            hasher.updateString(call.lane.name)
            hasher.updateString(call.pass)
            hasher.updateString(call.outcome.name)
            hasher.updateInt(call.narrowedColumns)
            hasher.updateInt(call.fixedColumns)
            hasher.hashSize(call.input)
            hasher.hashSize(call.output)
            hasher.hashImpact(call.structuralImpact)
        }
        hasher.updateInt(effort.preparationStages.size)
        for (stage in effort.preparationStages) {
            hasher.updateString(stage.lane.name)
            hasher.updateString(stage.stage.name)
            hasher.updateString(stage.outcome.name)
            hasher.hashSize(stage.input)
            hasher.hashSize(stage.output)
        }
    }
    return hasher.digestHex()
}

private fun chargesSignature(effort: PresolveEffortStats): String {
    val hasher = Sha256()
    hasher.updateString("klause-presolve-charges-v1")
    hasher.hashNullableLong(effort.work)
    hasher.hashNullableLong(effort.allowance)
    hasher.hashNullableInt(effort.rounds)
    hasher.hashNullableLong(effort.probeCalls)
    hasher.hashNullableLong(effort.rootConstructionEntries)
    hasher.hashNullableLong(effort.rootPropagationWork)
    hasher.hashNullableLong(effort.entrySizeVisits)
    val calls = effort.passCalls.entries.sortedBy { it.key }
    hasher.updateInt(calls.size)
    for ((pass, count) in calls) {
        hasher.updateString(pass)
        hasher.updateInt(count)
    }
    hasher.updateInt(effort.invocations.size)
    for (call in effort.invocations) {
        hasher.updateString(call.lane.name)
        hasher.updateString(call.pass)
        hasher.updateLong(call.work)
        hasher.updateLong(call.rebuildWork)
        hasher.updateLong(call.nativeWork)
    }
    hasher.updateInt(effort.preparationStages.size)
    for (stage in effort.preparationStages) {
        hasher.updateString(stage.lane.name)
        hasher.updateString(stage.stage.name)
        hasher.updateLong(stage.work)
        hasher.updateLong(stage.nativeWork)
    }
    return hasher.digestHex()
}

private fun passSignature(pass: String, invocations: List<PresolveInvocationStats>): String {
    val hasher = Sha256()
    hasher.updateString("klause-presolve-pass-v1")
    hasher.updateString(pass)
    hasher.updateInt(invocations.size)
    for (call in invocations) {
        hasher.updateString(call.lane.name)
        hasher.updateString(call.outcome.name)
        hasher.updateLong(call.work)
        hasher.updateLong(call.rebuildWork)
        hasher.updateLong(call.nativeWork)
        hasher.updateInt(call.narrowedColumns)
        hasher.updateInt(call.fixedColumns)
        hasher.hashSize(call.input)
        hasher.hashSize(call.output)
        hasher.hashImpact(call.structuralImpact)
    }
    return hasher.digestHex()
}

private fun stageSignature(stage: String, observations: List<PresolvePreparationStats>): String {
    val hasher = Sha256()
    hasher.updateString("klause-presolve-stage-v1")
    hasher.updateString(stage)
    hasher.updateInt(observations.size)
    for (obs in observations) {
        hasher.updateString(obs.lane.name)
        hasher.updateString(obs.outcome.name)
        hasher.updateLong(obs.work)
        hasher.updateLong(obs.nativeWork)
        hasher.hashSize(obs.input)
        hasher.hashSize(obs.output)
    }
    return hasher.digestHex()
}

private fun Sha256.hashSize(size: PresolveSizeStats) {
    updateInt(size.factors)
    updateInt(size.booleans)
    updateInt(size.integers)
    updateInt(size.reals)
    hashNullableLong(size.occurrences)
}

private fun Sha256.hashImpact(impact: Map<String, Long>) {
    val entries = impact.entries.sortedBy { it.key }
    updateInt(entries.size)
    for ((key, value) in entries) {
        updateString(key)
        updateLong(value)
    }
}

private fun Sha256.hashNullableInt(value: Int?) {
    updateBoolean(value != null)
    if (value != null) updateInt(value)
}

private fun Sha256.hashNullableLong(value: Long?) {
    updateBoolean(value != null)
    if (value != null) updateLong(value)
}
