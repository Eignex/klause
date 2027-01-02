package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.open.ExactNraAssignment
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.withStats
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.BlockBudgetShare
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.polynomial.forBlock
import com.eignex.klause.solver.pipeline.polynomial.solveIndependentBlocks
import com.eignex.klause.solver.pipeline.polynomial.solveLinearBlock
import com.eignex.klause.solver.pipeline.polynomial.supportsBlockDecomposition
import com.eignex.klause.solver.pipeline.polynomial.toAlgebraicReal
import com.eignex.klause.solver.pipeline.polynomial.tryLinearOrFiniteBlock
import com.eignex.klause.solver.pipeline.polynomial.unsupportedBlock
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
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.theory.PolynomialTheoryExecution
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.solver.theory.polynomialRequest
import com.eignex.klause.solver.theory.withSourceSemantics
import com.eignex.klause.source.SourceSolveArm
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.stats.withComponents
import com.eignex.klause.util.ExecutionControl

@Suppress("LongParameterList")
internal fun executeNonlinearIntegerWithBlocks(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    arithmetic: SourceArithmetic,
    tuning: EngineTuning,
    sourceArms: List<SourceSolveArm> = emptyList(),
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
            (engine.isWitnessOnly || params.maximumCandidates != 0L) &&
            (!engine.usesLocalSearch || params.maximumMoves != 0L) &&
            params.polynomial.maximumWork != 0L &&
            params.polynomial.strategy.supportsBlockDecomposition
        ) {
            solveNonlinearIntegerBlocks(layout, params, engine, cores, tuning, sourceArms)?.let {
                return it.withSourceSemantics(semantics)
            }
        }
    }
    val whole = OpenTheoryPipeline.execute(
        request, params, engine, cores, arithmetic, tuning, sourceArms,
    )
    if (layoutStats == null) return whole
    return whole.copy(result = whole.result.withStats(whole.result.stats.withComponents(layoutStats)))
}

@Suppress("LongParameterList")
private fun solveNonlinearIntegerBlocks(
    layout: IndependentLayout,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
    sourceArms: List<SourceSolveArm>,
): PolynomialTheoryExecution? {
    val polynomial = params.polynomial
    return solveIndependentBlocks(
        layout,
        polynomial,
        engine,
        params.nodeBudget ?: polynomial.strategy.nodeBudget,
        if (engine.isWitnessOnly) Long.MAX_VALUE
        else minOf(params.maximumCandidates, polynomial.strategy.backtrack.decisionLimit),
        if (engine.usesLocalSearch) minOf(params.maximumMoves, polynomial.strategy.localSearch.moveLimit)
        else Long.MAX_VALUE,
        sourceArms = sourceArms,
        solveBlock = { block, share, arms ->
            solveNonlinearIntegerBlock(block, params, share, engine, cores, tuning, arms)
        },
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
    sourceArms: List<SourceSolveArm>,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(block, params.polynomial, share, engine, cores, blockStop, tuning, sourceArms)
        ?.let { return it }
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
                plan.polynomialRequest(), blockPoly, engine, cores, tuning, sourceArms,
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
            NonlinearIntegerTheoryRequest(execution.sourceOrNull, plan),
            blockNia,
            engine,
            cores,
            SourceArithmetic.EXACT,
            tuning,
            sourceArms,
        )

        is PreparedExecution.Polynomial -> OpenTheoryPipeline.execute(
            plan.polynomialRequest(),
            blockPoly,
            engine,
            cores,
            tuning,
            sourceArms,
        )

        is PreparedExecution.FiniteLinear -> solveLinearBlock(
            block, execution.ownership, params.polynomial, share, engine, cores, tuning, sourceArms,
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
