package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.config.pipelineConfigError

// Kept apart from the option declarations, and read only once a backtrack option is set: every process initializes the
// declarations, and creating these edits there costs a measurable part of a short run.
internal val BACKTRACK_EDITS = ExecutionOptionEdits<BacktrackParams>(ExecutionOptionScope.BACKTRACK) {
    ExecutionOption.maxDecisions.sets { copy(maxDecisions = it) }
    ExecutionOption.luby.sets { copy(lubyRestartBase = it) }
    ExecutionOption.adaptiveRestart.sets { copy(adaptiveRestart = it) }
    ExecutionOption.emaRestart.sets { copy(emaRestart = it) }
    ExecutionOption.phaseSaving.sets { copy(phaseSaving = it) }
    ExecutionOption.targetPhasing.sets { copy(targetPhasing = it) }
    ExecutionOption.solutionPhasing.sets { copy(solutionPhasing = it) }
    ExecutionOption.rephaseInterval.sets { copy(rephaseInterval = it) }
    ExecutionOption.maxLearned.sets { copy(maxLearnedClauses = it) }
    ExecutionOption.learnedMemoryWork.sets { copy(learnedMemoryWork = it) }
    ExecutionOption.learnedMemoryScratchBytes.sets { copy(learnedMemoryScratchBytes = it) }
    ExecutionOption.lbdGlue.sets { copy(lbdGlueThreshold = it) }
    ExecutionOption.tieredDb.sets { copy(tieredLearnedDb = it) }
    ExecutionOption.midLbd.sets { copy(midLbdThreshold = it) }
    ExecutionOption.vivification.sets { copy(vivification = it) }
    ExecutionOption.vivifyBatch.sets { copy(vivifyBatch = it) }
    ExecutionOption.subsumption.sets { copy(subsumption = it) }
    ExecutionOption.subsumeBatch.sets { copy(subsumeBatch = it) }
    ExecutionOption.inprocessingCadence.sets { copy(inprocessingCadence = it) }
    ExecutionOption.rootSimplification.sets { copy(rootSimplification = it) }
    ExecutionOption.rootSimplifyBatch.sets { copy(rootSimplifyBatch = it) }
    ExecutionOption.rootProbeBatch.sets { copy(rootProbeBatch = it) }
    ExecutionOption.rootProbeImplications.sets { copy(rootProbeImplications = it) }
    ExecutionOption.rootProbeBinaryGate.sets { copy(rootProbeBinaryGate = it) }
    ExecutionOption.rootProbeGeneralGate.sets { copy(rootProbeGeneralGate = it) }
    ExecutionOption.rootProbeWork.sets { copy(rootProbeWork = it) }
    ExecutionOption.inprocessingWork.sets { copy(inprocessingWork = it) }
    ExecutionOption.inprocessingRootWork.sets { copy(inprocessingRootWork = it) }
    ExecutionOption.inprocessingProbeWork.sets { copy(inprocessingProbeWork = it) }
    ExecutionOption.inprocessingProbeInterval.sets { copy(inprocessingProbeInterval = it) }
    ExecutionOption.inprocessingSubsumeWork.sets { copy(inprocessingSubsumeWork = it) }
    ExecutionOption.inprocessingVivifyWork.sets { copy(inprocessingVivifyWork = it) }
    ExecutionOption.inprocessingInterval.sets { copy(inprocessingInterval = it) }
    ExecutionOption.inprocessingGrowth.sets { copy(inprocessingGrowth = it) }
    ExecutionOption.inprocessingCooldown.sets { copy(inprocessingCooldown = it) }
    ExecutionOption.inprocessingWarmupWork.sets { copy(inprocessingWarmupWork = it) }
    ExecutionOption.lpAutoOffReprobe.sets { copy(lpPlan = lpPlan.copy(autoOffReprobe = it)) }
    ExecutionOption.lpComponentSplit.sets { copy(lpPlan = lpPlan.copy(componentSplit = it)) }
    ExecutionOption.lpComponentReuse.sets { copy(lpPlan = lpPlan.copy(componentReuse = it)) }
    ExecutionOption.lpAdaptiveWork.sets { copy(lpPlan = lpPlan.copy(boundAdaptiveWork = it)) }
    ExecutionOption.lpBranching.sets { copy(lpPlan = lpPlan.copy(branching = it)) }
    ExecutionOption.lpDirectionalAdvice.sets { copy(lpDirectionalAdvice = it) }
    ExecutionOption.lpRootCuts.sets { copy(lpPlan = lpPlan.copy(rootCutHarvest = it)) }
    ExecutionOption.pbLearning.sets { copy(pbLearning = it) }
    ExecutionOption.integerRowLearning.sets { copy(integerRowLearning = it) }
    ExecutionOption.integerRowAdmission.sets { copy(integerRowAdmission = it) }
    ExecutionOption.integerRowReuse.sets { copy(integerRowReuse = it) }
    ExecutionOption.arithmeticLearningWork.sets(::requireLearningAllowance) { copy(arithmeticLearningWork = it) }
    ExecutionOption.arithmeticLearningAllocationBytes.sets(::requireLearningAllowance) {
        copy(arithmeticLearningAllocationBytes = it)
    }
    ExecutionOption.costAwarePropagation.sets { copy(costAwarePropagation = it) }
    ExecutionOption.objectiveGuidedValues.sets { copy(objectiveGuidedValues = it) }
    ExecutionOption.variableSelector.sets { copy(variableSelector = it.selector(randomSeed)) }
    ExecutionOption.valueSelector.sets { copy(valueSelector = it.selector()) }
}

// Checked when a plan reads the option, not when it is decoded: `validateKnown` rejects every value that fails to
// decode, also on a route that never reads it.
private fun requireLearningAllowance(value: Long) {
    if (value < 0) pipelineConfigError("arithmetic learning allowances must be non-negative")
}
