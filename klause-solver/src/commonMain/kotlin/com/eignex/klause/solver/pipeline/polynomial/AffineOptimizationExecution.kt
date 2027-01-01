package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceSolveArm

// Optimize an affine source objective with exact rational or algebraic results.
// The quadratic source executor preserves attainment, strict limits and objective direction.
// minimize rejects continuous objective costs; this entry point accepts them.
// `onAccepted` observes accepted incumbents through the quadratic publication contract.
internal fun OpenTheoryPipeline.optimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    cores: Int = 1,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: List<SourceSolveArm> = emptyList(),
): QuadraticOptimizationExecution = minimize(
    request.affineOperation(objective, sense), objective.toQuadraticObjectiveSpec(), params, engine, sense, cores,
    onAccepted, tuning, sourceArms,
)
