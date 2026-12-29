package com.eignex.klause.backtrack

import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationPreparation
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.RetainedBooleanClause
import com.eignex.klause.propagation.SharedPropagationIndexes
import com.eignex.klause.util.ExecutionControl

// The propagation settings of a search over one problem. A session prepared in slices replaces one built at once, so
// both read them here.

internal fun BacktrackParams.propagationSession(
    problem: BakedProblem,
    projection: PropagationProblem,
    cancellation: ExecutionControl,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    rebindable: Boolean = false,
): PropagationSession = PropagationSession(
    projection,
    cancellation,
    propagationCancelFloor,
    nativeSat = nativeSat ?: true,
    pbLearning = learnsPbRows(problem),
    costAware = costAwarePropagation,
    cumulativeUnarySubsets = usesCumulativeUnarySubsets(problem),
    retainedRootClauses = retainedRootClauses,
    rebindable = rebindable,
)

internal fun BacktrackParams.propagationPreparation(
    problem: BakedProblem,
    cancellation: ExecutionControl,
    retainedRootClauses: List<RetainedBooleanClause> = emptyList(),
    sharedIndexes: SharedPropagationIndexes? = null,
    allowMixedClauseWatches: Boolean = false,
    nativeWatchProjection: PropagationProblem? = null,
): PropagationPreparation = PropagationPreparation(
    problem,
    cancellation,
    propagationCancelFloor,
    learnsPbRows(problem),
    cumulativeUnarySubsets = usesCumulativeUnarySubsets(problem),
    costAware = costAwarePropagation,
    retainedRootClauses = retainedRootClauses,
    sharedIndexes = sharedIndexes,
    allowMixedClauseWatches = allowMixedClauseWatches,
    nativeWatchProjection = nativeWatchProjection,
)

internal fun PropagationSession.configureLearning(params: BacktrackParams, problem: BakedProblem) {
    if (params.effectiveIntegerRowLearning(problem)) enableIntegerRowLearning()
    configureArithmeticLearning(params.arithmeticLearningWork, params.arithmeticLearningAllocationBytes)
    configureScheduling(params.costAwarePropagation)
}

internal fun BacktrackParams.effectiveIntegerRowLearning(problem: BakedProblem): Boolean =
    integerRowLearning ?: (problem.numIntVars > 0)

private fun BacktrackParams.learnsPbRows(problem: BakedProblem): Boolean = pbLearning ?: (problem.numIntVars == 0)

// Additional native scheduling bounds can disrupt LP branch guidance.
private fun BacktrackParams.usesCumulativeUnarySubsets(problem: BakedProblem): Boolean =
    problem.numRealVars == 0 &&
        lpPlan.copy(branching = true, rootCutHarvest = true).hasDefaultNumericalSettings() &&
        lpConfig.let { config ->
            config == null || (config.emphasis == LpEmphasis.OFF && config.overrides.values.none { it })
        }
