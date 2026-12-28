package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.open.withStats
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.BlockBudgetShare
import com.eignex.klause.solver.pipeline.polynomial.activeBacktrackCap
import com.eignex.klause.solver.pipeline.polynomial.activeLocalSearchCap
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.polynomial.forBlock
import com.eignex.klause.solver.pipeline.polynomial.solveIndependentBlocks
import com.eignex.klause.solver.pipeline.polynomial.solveLinearBlock
import com.eignex.klause.solver.pipeline.polynomial.supportsBlockDecomposition
import com.eignex.klause.solver.pipeline.polynomial.toAlgebraicReal
import com.eignex.klause.solver.pipeline.polynomial.tryLinearOrFiniteBlock
import com.eignex.klause.solver.pipeline.polynomial.unsupportedBlock
import com.eignex.klause.solver.pipeline.polynomial.usesBacktrack
import com.eignex.klause.solver.pipeline.polynomial.usesLocalSearch
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.stats.withComponents
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.ExecutionControl

@Suppress("LongParameterList")
internal fun executeNonlinearIntegerWithBlocks(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    arithmetic: SourceArithmetic,
    tuning: EngineTuning,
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
            solveNonlinearIntegerBlocks(layout, params, engine, cores, tuning)?.let {
                return it.withSourceSemantics(semantics)
            }
        }
    }
    val whole = OpenTheoryPipeline.execute(
        request, params, engine, cores, arithmetic, tuning.bnb, tuning.backtrack, tuning.lp,
    )
    if (layoutStats == null) return whole
    return whole.copy(result = whole.result.withStats(whole.result.stats.withComponents(layoutStats)))
}

private fun solveNonlinearIntegerBlocks(
    layout: IndependentLayout,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
): PolynomialTheoryExecution? {
    val polynomial = params.polynomial
    return solveIndependentBlocks(
        layout,
        polynomial,
        engine,
        params.nodeBudget ?: polynomial.strategy.backtrack.nodeBudget ?: polynomial.strategy.localSearch.nodeBudget,
        if (engine.usesBacktrack()) {
            minOf(params.maximumCandidates, polynomial.activeBacktrackCap(engine))
        } else {
            Long.MAX_VALUE
        },
        if (engine.usesLocalSearch()) {
            minOf(params.maximumMoves, polynomial.activeLocalSearchCap(engine))
        } else {
            Long.MAX_VALUE
        },
        solveBlock = { block, share -> solveNonlinearIntegerBlock(block, params, share, engine, cores, tuning) },
        assembleWitness = { witness, _ ->
            assembleNonlinearIntegerWitness(layout.selection.problem, witness) to PolynomialTheoryStats()
        },
    )
}

@Suppress("LongParameterList")
private fun solveNonlinearIntegerBlock(
    block: IndependentSourceProjection,
    params: NonlinearIntegerTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(block, params.polynomial, share, engine, cores, blockStop, tuning)?.let { return it }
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
                plan.polynomialRequest(), blockPoly, engine, cores, tuning.bnb, tuning.localSearch, tuning.backtrack,
                tuning.lpEngine,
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
            tuning.bnb,
            tuning.backtrack,
            tuning.lp,
        )

        is PreparedExecution.Polynomial -> OpenTheoryPipeline.execute(
            plan.polynomialRequest(),
            blockPoly,
            engine,
            cores,
            tuning.bnb,
            tuning.localSearch,
            tuning.backtrack,
            tuning.lpEngine,
        )

        is PreparedExecution.FiniteLinear -> solveLinearBlock(
            block, execution.ownership, params.polynomial, share, engine, cores, tuning,
        ) { plan } ?: unsupportedBlock(share, blockStop)

        is PreparedExecution.Declined, is PreparedExecution.Transcendental -> unsupportedBlock(share, blockStop)
    }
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
