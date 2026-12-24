package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.finite.FiniteSolveImprovement
import com.eignex.klause.solver.pipeline.finite.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.finite.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import kotlin.test.assertIs

// A request without presolve and LP bounding, which minimizes `objective` when there is one.
internal fun plainRequest(
    problem: Problem,
    objective: LinearObjective?,
    engine: FiniteEngine,
    options: ExecutionOptions = ExecutionOptions(),
    nodeBudget: NodeBudget? = null,
    arms: Int? = null,
): FiniteSolveRequest = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = arms).finiteRequest(
    FiniteSolveShape(problem, objective != null, false, objective), engine, PresolveConfig.NONE,
    executionOptions = options, nodeBudget = nodeBudget,
)

// Solves a request that has to run to a completed outcome.
internal fun FiniteSolveRequest.complete(
    onImprovement: (FiniteSolveImprovement) -> Unit = {},
    onSample: (Sample) -> Unit = {},
): FiniteSolveOutcome.Completed = assertIs<FiniteSolveOutcome.Completed>(
    FinitePipeline.solve(this, FiniteSolveCallbacks(onSample, onImprovement)).outcome,
)
