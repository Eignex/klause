package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.theory.PolynomialTheoryRequest

internal fun PolynomialTheoryRequest.affineOperation(
    objective: LinearObjective,
    sense: ObjectiveSense,
): PolynomialTheoryRequest = PolynomialTheoryRequest(
    problemOrNull, preparedPlan.withObjective(objective, sense == ObjectiveSense.MAXIMIZE),
    sourcePreparation, originalPlan.withObjective(objective, sense == ObjectiveSense.MAXIMIZE),
    gapTolerance,
)
