package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.BlockBudget
import com.eignex.klause.solver.pipeline.polynomial.BlockBudgetShare
import com.eignex.klause.solver.pipeline.polynomial.PolynomialBlockRunner
import com.eignex.klause.solver.pipeline.polynomial.UnusedDomainStatus
import com.eignex.klause.solver.pipeline.polynomial.activeBacktrackCap
import com.eignex.klause.solver.pipeline.polynomial.activeLocalSearchCap
import com.eignex.klause.solver.pipeline.polynomial.blockIncompleteReason
import com.eignex.klause.solver.pipeline.polynomial.blockOrder
import com.eignex.klause.solver.pipeline.polynomial.blockTheoryParams
import com.eignex.klause.solver.pipeline.polynomial.checkUnusedVariableDomains
import com.eignex.klause.solver.pipeline.polynomial.engineCancellation
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.polynomial.forBlock
import com.eignex.klause.solver.pipeline.polynomial.solvePolynomialFiniteBlock
import com.eignex.klause.solver.pipeline.polynomial.supportsBlockDecomposition
import com.eignex.klause.solver.pipeline.polynomial.toAlgebraicReal
import com.eignex.klause.solver.pipeline.polynomial.tryLinearOrFiniteBlock
import com.eignex.klause.solver.pipeline.polynomial.usesBacktrack
import com.eignex.klause.solver.pipeline.polynomial.usesLocalSearch
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.ExecutionControl

@Suppress("LongParameterList")
internal fun executeNonlinearIntegerWithBlocks(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    arithmetic: SourceArithmetic,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialTheoryExecution {
    require(cores > 0)
    val projection = (request.preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection
    val semantics = request.preparedPlan.sourceSemantics
    var layoutStats: IndependentComponentStats? = null
    if (projection != null && arithmetic == SourceArithmetic.EXACT) {
        val stop = params.polynomial.timeout.withAccounting(params.polynomial.cancellation) or
            params.polynomial.cancellation
        val layout = projection.projections.independentLayout(ExecutionControl { stop() })
        layoutStats = layout.stats
        if (layout.groups.size > 1 &&
            (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS || params.maximumCandidates != 0L) &&
            (engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.FIXED || params.maximumMoves != 0L) &&
            params.polynomial.maximumWork != 0L &&
            params.polynomial.strategy.supportsBlockDecomposition
        ) {
            solveNonlinearIntegerBlocks(
                projection, layout, params, engine, cores, bnbTuning, localSearchTuning, backtrackTuning,
                lpEngineTuning,
            )?.let {
                return it.withSourceSemantics(semantics)
            }
        }
    }
    val whole = OpenTheoryPipeline.execute(
        request, params, engine, cores, arithmetic, bnbTuning, backtrackTuning, lpEngineTuning,
    )
    if (layoutStats == null) return whole
    return whole.copy(
        result = when (val verdict = whole.result) {
            is OpenTheoryResult.Sat -> verdict.copy(
                stats = verdict.stats.copy(
                    presolve = (verdict.stats.presolve ?: PresolveStats()).copy(components = layoutStats),
                ),
            )

            is OpenTheoryResult.Unsat -> verdict.copy(
                stats = verdict.stats.copy(
                    presolve = (verdict.stats.presolve ?: PresolveStats()).copy(components = layoutStats),
                ),
            )

            is OpenTheoryResult.Unknown -> verdict.copy(
                stats = verdict.stats.copy(
                    presolve = (verdict.stats.presolve ?: PresolveStats()).copy(components = layoutStats),
                ),
            )
        },
    )
}

private fun solveNonlinearIntegerBlocks(
    projection: FactorPolynomialProjection,
    layout: IndependentLayout,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialTheoryExecution? {
    val polynomial = params.polynomial
    val stop = polynomial.timeout.withAccounting(polynomial.cancellation) or polynomial.cancellation
    val model = projection.model
    val unusedStatus = checkUnusedVariableDomains(model)
    if (unusedStatus == UnusedDomainStatus.INVALID) return null
    if (unusedStatus == UnusedDomainStatus.EMPTY) {
        val stats = SolveStats.EMPTY.copy(presolve = PresolveStats(components = layout.stats))
        return PolynomialTheoryExecution(OpenTheoryResult.Unsat(stats), PolynomialTheoryStats())
    }
    val engineStop = engineCancellation(polynomial, engine)
    val blocks = layout.selection.projectBlocks(
        layout.groups,
        ExecutionControl { stop() || engineStop() },
        includeUnused = false,
    )?.sortedWith(blockOrder) ?: return null
    val budget = BlockBudget(
        stop = stop or engineStop,
        timeout = polynomial.timeout,
        cancellation = polynomial.cancellation or engineStop,
        maximumWork = polynomial.maximumWork,
        nodeBudget = params.nodeBudget ?: polynomial.strategy.backtrack.nodeBudget
            ?: polynomial.strategy.localSearch.nodeBudget,
        maximumCandidates = if (engine.usesBacktrack()) {
            minOf(params.maximumCandidates, polynomial.activeBacktrackCap(engine))
        } else {
            Long.MAX_VALUE
        },
        maximumMoves = if (engine.usesLocalSearch()) {
            minOf(params.maximumMoves, polynomial.activeLocalSearchCap(engine))
        } else {
            Long.MAX_VALUE
        },
        usesBacktrack = engine.usesBacktrack(),
        usesLocalSearch = engine.usesLocalSearch(),
    )
    return PolynomialBlockRunner(
        model = model,
        blocks = blocks,
        budget = budget,
        solveBlock = { block, share ->
            solveNonlinearIntegerBlock(
                block, params, share, engine, cores, bnbTuning, localSearchTuning, backtrackTuning, lpEngineTuning,
            )
        },
        assembleWitness = { witness, _ -> assembleNonlinearIntegerWitness(model, witness) to PolynomialTheoryStats() },
        finalizeStats = { raw, outcomes ->
            raw.copy(
                presolve = (raw.presolve ?: PresolveStats()).copy(
                    components = layout.stats.copy(outcomes = outcomes),
                ),
            )
        },
    ).execute()
}

@Suppress("LongParameterList")
private fun solveNonlinearIntegerBlock(
    block: IndependentSourceProjection,
    params: NonlinearIntegerTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(
        block, params.polynomial, share, engine, cores, blockStop, bnbTuning, localSearchTuning, backtrackTuning,
        lpEngineTuning,
    )?.let { return it }
    val blockPoly = params.polynomial.forBlock(share)
    val blockNia = params.copy(
        polynomial = blockPoly,
        maximumCandidates = share.maximumCandidates,
        maximumMoves = share.maximumMoves,
        nodeBudget = share.nodeBudget,
    )
    if (blockModel.numIntVars == 0) {
        val plan = blockModel.preparePolynomialExecutionPlan(projections = block.selection, cancellation = blockStop)
        if (plan.execution is PreparedExecution.Polynomial) {
            return OpenTheoryPipeline.execute(
                plan.polynomialRequest(), blockPoly, engine, cores, bnbTuning, localSearchTuning, backtrackTuning,
                lpEngineTuning,
            )
        }
    }
    val plan = blockModel.prepareExecutionPlan(
        blockModel,
        objective = null,
        maximize = false,
        preferFinite = false,
        providers = block.selection.providers,
        projections = block.selection,
        cancellation = blockStop,
    )
    return when (val execution = plan.execution) {
        is PreparedExecution.NonlinearInteger -> OpenTheoryPipeline.execute(
            NonlinearIntegerTheoryRequest(execution.source, plan),
            blockNia,
            engine,
            cores,
            SourceArithmetic.EXACT,
            bnbTuning,
            backtrackTuning,
            lpEngineTuning,
        )

        is PreparedExecution.Polynomial -> OpenTheoryPipeline.execute(
            plan.polynomialRequest(),
            blockPoly,
            engine,
            cores,
            bnbTuning,
            localSearchTuning,
            backtrackTuning,
            lpEngineTuning,
        )

        is PreparedExecution.FiniteLinear -> solveFiniteLinearBlock(
            block,
            plan,
            execution,
            params.polynomial,
            share,
            engine,
            cores,
            blockStop,
            bnbTuning,
            localSearchTuning,
            backtrackTuning,
            lpEngineTuning,
        )

        is PreparedExecution.Declined, is PreparedExecution.Transcendental -> PolynomialTheoryExecution(
            OpenTheoryResult.Unknown(
                blockIncompleteReason(share, blockStop, TerminationReason.Unsupported),
                SolveStats.EMPTY,
            ),
            PolynomialTheoryStats(),
        )
    }
}

@Suppress("LongParameterList")
private fun solveFiniteLinearBlock(
    block: IndependentSourceProjection,
    plan: PreparedSourcePlan,
    execution: PreparedExecution.FiniteLinear,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    blockStop: ExecutionControl,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val result = when {
        execution.ownership.theoryPipeline == ProblemPipeline.FINITE_CP &&
            blockModel.numRealVars == 0 &&
            engine != FiniteEngine.LOCAL_SEARCH &&
            engine != FiniteEngine.ALNS &&
            plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable ->
            solvePolynomialFiniteBlock(
                block.selection, params.strategy.backtrack, share, backtrackTuning, lpEngineTuning,
            )

        execution.ownership.theoryPipeline == ProblemPipeline.EXACT_LRA ||
            execution.ownership.theoryPipeline == ProblemPipeline.EXACT_LIRA -> {
            val request = OpenTheoryRequest(blockModel, null, componentPlan = execution.ownership)
            val theoryParams = blockTheoryParams(params, share, engine)
            val satisfied = OpenTheoryPipeline.execute(
                request, theoryParams, engine, cores, null, bnbTuning, localSearchTuning, backtrackTuning,
                lpEngineTuning,
            ) as OpenTheoryExecution.Satisfy
            satisfied.result
        }

        else -> null
    }
    val verdict = result ?: OpenTheoryResult.Unknown(
        blockIncompleteReason(share, blockStop, TerminationReason.Unsupported),
        SolveStats.EMPTY,
    )
    return PolynomialTheoryExecution(verdict, PolynomialTheoryStats())
}

private fun assembleNonlinearIntegerWitness(
    model: Problem,
    witness: SourceCoordinateWitness,
): OpenTheoryAssignment {
    val bools = BooleanArray(model.numBoolVars) { witness.boolValue(it) }
    val ints = Array(model.numIntVars) { witness.integer(it) }
    val reals = List(model.numRealVars) { id -> witness.real(id).toAlgebraicReal() }
    return OpenTheoryAssignment.Rebuilt(
        OpenTheoryAssignment.ExactNra(ExactNraAssignment(bools, reals)),
        bools,
        ints,
    )
}
