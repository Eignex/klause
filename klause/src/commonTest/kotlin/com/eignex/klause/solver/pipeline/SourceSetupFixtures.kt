package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.finite.SourceFiniteControls
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl

internal fun prepareSource(
    source: SourceAttachment,
    operation: ExecutionOperation = ExecutionOperation.SATISFY,
    engine: FiniteEngine = FiniteEngine.BACKTRACK,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    providers: FactorProjectionProviders = source.providers,
    cancellation: ExecutionControl = ExecutionControl.Never,
    boundCancellation: ExecutionControl = cancellation,
): PreparedSourceInvocation = SourceSetup.prepare(
    SourceSetupRequest(
        source, operation, engine, objective, maximize, providers, cancellation, boundCancellation,
    ),
)

internal fun prepareSource(
    source: LinearSourceProblem,
    operation: ExecutionOperation = ExecutionOperation.SATISFY,
    engine: FiniteEngine = FiniteEngine.BACKTRACK,
    maximize: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourceInvocation = prepareSource(
    SourceAttachment(source, ProblemSettings()), operation, engine, maximize = maximize, cancellation = cancellation,
)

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

// A rational linear source over one unbounded integer column, without a row.
internal fun freeIntegerSource() = SourceAttachment(
    LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
)
