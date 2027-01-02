package com.eignex.klause.solver.execution

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.plan.PreparedSourcePlan

internal fun EngineInvocation(
    preparedPlan: PreparedSourcePlan,
    model: ModelIdentity,
    executionObjective: Objective? = preparedPlan.objective,
    sourceAssumptions: Assumptions = Assumptions.None,
    executionAssumptions: Assumptions = sourceAssumptions,
    scope: SourceScope? = null,
    condition: SourceCondition? = null,
): EngineInvocation = EngineInvocation(
    preparedPlan.planView,
    model,
    executionObjective,
    sourceAssumptions,
    executionAssumptions,
    scope,
    condition,
)
