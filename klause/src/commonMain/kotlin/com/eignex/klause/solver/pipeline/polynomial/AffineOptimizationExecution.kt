package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine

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
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): QuadraticOptimizationExecution = minimize(
    request.affineOperation(objective, sense), objective.toQuadraticObjectiveSpec(), params, engine, sense, cores,
    onAccepted, bnbTuning, backtrackTuning, lpEngineTuning,
)
