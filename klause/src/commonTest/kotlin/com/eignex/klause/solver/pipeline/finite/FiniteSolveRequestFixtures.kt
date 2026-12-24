package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.util.ExecutionControl

internal fun finiteRequest(
    shape: FiniteSolveShape,
    engine: FiniteEngine = FiniteEngine.FIXED,
    presolveConfig: PresolveConfig = PresolveConfig.NONE,
    explicitPresolveConfig: Boolean = false,
    presolveBudget: PresolveBudget? = null,
    randomSeed: Long = 17L,
    lpConfig: LpConfig = LpConfig.AUTO,
    nodeBudget: NodeBudget? = null,
    solutionCap: Long? = null,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): FiniteSolveRequest = FiniteSolveRequest(
    shape, engine, presolveConfig, explicitPresolveConfig, false, ExecutionControl.Never,
    presolveBudget = presolveBudget, cores = 1, executionOptions = ExecutionOptions(),
    randomSeed = randomSeed, defaultArms = 1, lpConfig = lpConfig,
    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = nodeBudget,
    solveBudgetMillis = null, allSolutions = false, solutionCap = solutionCap,
    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null, toleranceCheck = toleranceCheck,
)

internal fun backtrackRequest(
    shape: FiniteSolveShape,
    params: BacktrackParams = BacktrackParams(randomSeed = 0L),
): FiniteSolveRequest = FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(params))
