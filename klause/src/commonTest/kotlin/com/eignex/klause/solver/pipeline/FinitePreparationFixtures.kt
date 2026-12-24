package com.eignex.klause.solver.pipeline

import com.eignex.klause.portfolio.PreparedSourceHints
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FinitePipelinePreparation
import com.eignex.klause.solver.pipeline.finite.FinitePipelineRequest
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.heuristicHints
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertNotNull

// Prepares the finite route for its captured engine. A supplied configuration counts as an explicit choice;
// without one no presolve pass runs.
internal fun PreparedSourceInvocation.prepareFinite(presolveConfig: PresolveConfig? = null): FinitePipelinePreparation {
    val shape = finiteShape()
    return FinitePipeline.prepare(FinitePipelineRequest(
        shape.problem, request.engine, shape.linearObjective, presolveConfig ?: PresolveConfig.NONE,
        explicitPresolveConfig = presolveConfig != null, preparedPlan = shape.preparedPlan,
    ))
}

internal fun PreparedSourceInvocation.heuristicHints(
    preparation: FinitePipelinePreparation,
    strategy: ExecutionStrategy = ExecutionStrategy.LOCAL_SEARCH,
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourceHints? = heuristicHints(
    preparation.problem, preparation.objective, preparation.sourceMapping, cancellation, setOf(strategy),
    assertNotNull(preparation.executionPlan).capabilities,
)
