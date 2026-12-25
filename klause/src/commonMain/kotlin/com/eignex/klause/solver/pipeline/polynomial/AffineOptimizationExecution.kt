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
internal fun OpenTheoryPipeline.optimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
): QuadraticOptimizationExecution = optimize(request, objective, params, engine, sense, 1)

internal fun OpenTheoryPipeline.optimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
): QuadraticOptimizationExecution = minimize(
    request.affineOperation(objective, sense), objective.toQuadraticObjectiveSpec(), params, engine, sense, cores,
)

// Observe exact affine source incumbents through the quadratic publication contract.
internal fun OpenTheoryPipeline.optimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
): QuadraticOptimizationExecution = optimize(
    request, objective, params, engine, sense, cores, onAccepted, BnbTuning.DEFAULT,
)

internal fun OpenTheoryPipeline.optimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    cores: Int,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)?,
    bnbTuning: BnbTuning,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): QuadraticOptimizationExecution = minimize(
    request.affineOperation(objective, sense), objective.toQuadraticObjectiveSpec(), params, engine, sense, cores,
    onAccepted, bnbTuning, backtrackTuning, lpEngineTuning,
)
