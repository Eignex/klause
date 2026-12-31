package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.withLp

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
    ExecutionOption.lbdGlue.sets { copy(lbdGlueThreshold = it) }
    ExecutionOption.tieredDb.sets { copy(tieredLearnedDb = it) }
    ExecutionOption.midLbd.sets { copy(midLbdThreshold = it) }
    ExecutionOption.vivification.sets { copy(vivification = it) }
    ExecutionOption.subsumption.sets { copy(subsumption = it) }
    ExecutionOption.rootSimplification.sets { copy(rootSimplification = it) }
    ExecutionOption.lpBranching.sets { withLp(lpPlan = lpPlan.copy(branching = it)) }
    ExecutionOption.lpRootCuts.sets { withLp(lpPlan = lpPlan.copy(rootCutHarvest = it)) }
    ExecutionOption.pbLearning.sets { copy(pbLearning = it) }
    ExecutionOption.integerRowLearning.sets { copy(integerRowLearning = it) }
    ExecutionOption.costAwarePropagation.sets { copy(costAwarePropagation = it) }
    ExecutionOption.objectiveGuidedValues.sets { copy(objectiveGuidedValues = it) }
    ExecutionOption.variableSelector.sets { copy(variableSelector = it.selector(randomSeed)) }
    ExecutionOption.valueSelector.sets { copy(valueSelector = it.selector()) }
}
