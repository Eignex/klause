package com.eignex.klause.engine

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.NumberedScoreLift
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.bindNumberedObjective
import com.eignex.klause.util.ExecutionControl

internal class NumberedOptimization(
    original: BakedProblem,
    objective: Objective,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
) {
    private val bound = requireNotNull(original.bindNumberedObjective(objective)) {
        "objective support and private columns exceed the Boolean literal range"
    }
    val scope = NumberedBooleanScope(requireNotNull(bound.problem.sourceLayout), assumptions)
    val score = when (val boundObjective = bound.objective) {
        is LinearObjective -> boundObjective.compactObjective
        else -> ObjectiveScorer(boundObjective, NumberedScoreLift(scope))
    }
    val problem = when {
        bound.problem === original -> original.compactRoot
        original.projectionProviders != null ->
            bound.problem.bake(original.projectionProviders, cancellation).compactRoot
        else -> bound.problem.bake(cancellation).compactRoot
    }
}
