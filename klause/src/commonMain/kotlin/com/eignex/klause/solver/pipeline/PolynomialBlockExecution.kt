package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.PolynomialTheoryResource
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.SourceRealCoordinate
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.integer.execute
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.joinIndependentWitnesses
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.execute
import com.eignex.klause.solver.pipeline.polynomial.preparationStats
import com.eignex.klause.solver.pipeline.polynomial.reconstructSource
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.plan.requiresPolynomialCompletion
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.saturatedAdd
import kotlin.coroutines.cancellation.CancellationException
import kotlin.time.TimeSource

internal val PolynomialStrategyParams.supportsBlockDecomposition: Boolean
    get() = assumptions.hasNoPinsOrDeductions() &&
        backtrack.assumptions.hasNoPinsOrDeductions() &&
        localSearch.assumptions.hasNoPinsOrDeductions() &&
        backtrack.componentFactory == null &&
        backtrack.toleranceCheck == null &&
        backtrack.clauseExchange == null &&
        backtrack.cutExchange == null &&
        backtrack.sharedIncumbents == null &&
        backtrack.pooledIncumbents == null &&
        backtrack.improvedSolutionSink == null &&
        backtrack.globalVarBoundSink == null &&
        backtrack.globalVarLowerSupplier == null &&
        backtrack.globalVarUpperSupplier == null &&
        backtrack.globalVarImportSink == null &&
        backtrack.branchObserver == null &&
        backtrack.onEvent == null &&
        localSearch.initialAssignment == null &&
        localSearch.pooledIncumbents == null &&
        localSearch.lsObjective == null &&
        localSearch.onEvent == null

private fun Assumptions.hasNoPinsOrDeductions(): Boolean = isEmpty && deductions.isEmpty

internal fun executePolynomialWithBlocks(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution {
    require(cores > 0)
    if (request.preparedPlan.capabilities.admission(engine).runnable &&
        params.maximumWork != 0L &&
        params.strategy.supportsBlockDecomposition
    ) {
        val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
        val layout = request.independentLayout
            ?: request.preparedPlan.factorProjections?.independentLayout(ExecutionControl { stop() })
        if (layout != null && layout.groups.size > 1) {
            solvePolynomialBlocks(request, layout, params, engine, cores)?.let {
                return it.withSourceSemantics(request.preparedPlan.sourceSemantics)
            }
        }
    }
    return OpenTheoryPipeline.execute(request, params, engine, cores)
}

internal fun executeNonlinearIntegerWithBlocks(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    arithmetic: SourceArithmetic,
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
            solveNonlinearIntegerBlocks(projection, layout, params, engine, cores)?.let {
                return it.withSourceSemantics(semantics)
            }
        }
    }
    val whole = OpenTheoryPipeline.execute(request, params, engine, cores, arithmetic)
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

private fun solvePolynomialBlocks(
    request: PolynomialTheoryRequest,
    layout: IndependentLayout,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution? {
    val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    val model = layout.selection.problem
    if (model !== request.resolvedModel().source) return null
    val unusedStatus = checkUnusedVariableDomains(model)
    if (unusedStatus == UnusedDomainStatus.INVALID) return null
    if (unusedStatus == UnusedDomainStatus.EMPTY) {
        val base = request.preparationStats(SolveStats.EMPTY)
        val stats = base.copy(presolve = (base.presolve ?: PresolveStats()).copy(components = layout.stats))
        return PolynomialTheoryExecution(OpenTheoryResult.Unsat(stats), PolynomialTheoryStats())
    }
    val engineStop = engineCancellation(params, engine)
    val blocks = layout.selection.projectBlocks(
        layout.groups,
        ExecutionControl { stop() || engineStop() },
        includeUnused = false,
    )?.sortedWith(blockOrder) ?: return null
    val budget = BlockBudget(
        stop = stop or engineStop,
        timeout = params.timeout,
        cancellation = params.cancellation or engineStop,
        maximumWork = params.maximumWork,
        nodeBudget = params.strategy.backtrack.nodeBudget ?: params.strategy.localSearch.nodeBudget,
        maximumCandidates = params.activeBacktrackCap(engine),
        maximumMoves = params.activeLocalSearchCap(engine),
        usesBacktrack = engine.usesBacktrack(),
        usesLocalSearch = engine.usesLocalSearch(),
    )
    return PolynomialBlockRunner(
        model = model,
        blocks = blocks,
        budget = budget,
        solveBlock = { block, share -> solvePolynomialBlock(block, params, share, engine, cores) },
        assembleWitness = { witness, workLeft ->
            val scope = QuadraticNativeScope(
                params.copy(maximumWork = workLeft, cancellation = budget.cancellation),
                concurrent = false,
            )
            val published = assemblePolynomialWitness(request, model, witness, params, scope.polynomial)
            published to scope.polynomialStats
        },
        finalizeStats = { raw, outcomes ->
            val withPrep = request.preparationStats(raw)
            withPrep.copy(
                presolve = (withPrep.presolve ?: PresolveStats()).copy(
                    components = layout.stats.copy(outcomes = outcomes),
                ),
            )
        },
    ).execute()
}

private fun solveNonlinearIntegerBlocks(
    projection: FactorPolynomialProjection,
    layout: IndependentLayout,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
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
        solveBlock = { block, share -> solveNonlinearIntegerBlock(block, params, share, engine, cores) },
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

private val blockOrder = compareBy<IndependentSourceProjection>(
    { it.bools.size + it.ints.size + it.reals.size },
    { it.factors.size },
)

private enum class UnusedDomainStatus { VALID, EMPTY, INVALID }

private fun checkUnusedVariableDomains(model: Problem): UnusedDomainStatus {
    val bounds = model.intBounds
    for (id in 0 until model.numIntVars) {
        if (bounds.hasLower(id) && bounds.hasUpper(id) && bounds.lower(id) > bounds.upper(id)) {
            return UnusedDomainStatus.EMPTY
        }
    }
    for (id in 0 until model.numRealVars) {
        val lo = model.realLower[id]
        val hi = model.realUpper[id]
        if (lo.isNaN() || hi.isNaN()) return UnusedDomainStatus.INVALID
        if (lo > hi || lo == Double.POSITIVE_INFINITY || hi == Double.NEGATIVE_INFINITY) {
            return UnusedDomainStatus.EMPTY
        }
    }
    return UnusedDomainStatus.VALID
}

private class BlockBudget(
    val stop: ExecutionControl,
    val timeout: ExecutionControl,
    val cancellation: ExecutionControl,
    val maximumWork: Long?,
    val nodeBudget: NodeBudget?,
    val maximumCandidates: Long = Long.MAX_VALUE,
    val maximumMoves: Long = Long.MAX_VALUE,
    val usesBacktrack: Boolean = true,
    val usesLocalSearch: Boolean = true,
)

private class BlockBudgetShare(
    val timeout: ExecutionControl,
    val cancellation: ExecutionControl,
    val maximumWork: Long?,
    val nodeBudget: NodeBudget?,
    val maximumCandidates: Long = Long.MAX_VALUE,
    val maximumMoves: Long = Long.MAX_VALUE,
)

private class PolynomialBlockRunner(
    private val model: Problem,
    private val blocks: List<IndependentSourceProjection>,
    private val budget: BlockBudget,
    private val solveBlock: (IndependentSourceProjection, BlockBudgetShare) -> PolynomialTheoryExecution,
    private val assembleWitness: (SourceCoordinateWitness, Long?) -> Pair<OpenTheoryAssignment?, PolynomialTheoryStats>,
    private val finalizeStats: (SolveStats, List<String>) -> SolveStats,
) {
    private val started = TimeSource.Monotonic.markNow()
    private val solvedPoints = arrayOfNulls<OpenTheoryAssignment>(blocks.size)
    private val outcomes = Array(blocks.size) { "UNKNOWN" }
    private var searchStats = SolveStats.EMPTY
    private var polyStats = PolynomialTheoryStats()
    private var lastReason: TerminationReason? = null
    private var lastResource: PolynomialTheoryResource? = null
    private var remainingWork = budget.maximumWork
    private var remainingCandidates = budget.maximumCandidates
    private var remainingMoves = budget.maximumMoves

    fun execute(): PolynomialTheoryExecution {
        val undecided = ArrayList<Int>()
        // Pass 1 gives each block a fair share smallest-first so any easy UNSAT block refutes early.
        var visited = 0
        for (index in blocks.indices) {
            if (budgetExhausted()) break
            visited = index + 1
            if (runBlock(index, blocks.size - index)) {
                return PolynomialTheoryExecution(OpenTheoryResult.Unsat(report(visited)), polyStats)
            }
            if (solvedPoints[index] == null) undecided.add(index)
        }
        // Pass 2 donates leftover budget from fast SAT blocks to blocks that hit their pass-1 share.
        if (undecided.isNotEmpty() && visited == blocks.size) {
            for ((pos, blockIndex) in undecided.withIndex()) {
                if (budgetExhausted()) break
                if (runBlock(blockIndex, undecided.size - pos)) {
                    return PolynomialTheoryExecution(OpenTheoryResult.Unsat(report(blocks.size)), polyStats)
                }
            }
        }
        return finish(visited)
    }

    private fun finish(visited: Int): PolynomialTheoryExecution {
        val allSolved = visited == blocks.size && solvedPoints.all { it != null }
        if (allSolved && !budget.stop()) {
            val pairs = blocks.indices.map { idx -> blocks[idx] to requireNotNull(solvedPoints[idx]) }
            val joined = joinIndependentWitnesses(model, pairs, ExecutionControl { budget.stop() })
                as? SourceCoordinateWitness
            if (joined != null && !budget.stop()) {
                val (published, verifyStats) = assembleWitness(joined, remainingWork)
                polyStats = mergePolynomialStats(polyStats, verifyStats)
                remainingWork = remainingWork?.let { (it - verifyStats.workSpent).coerceAtLeast(0L) }
                if (published != null && !budget.stop()) {
                    return PolynomialTheoryExecution(OpenTheoryResult.Sat(published, report(blocks.size)), polyStats)
                }
            }
        }
        val reason = when {
            budget.timeout() -> TerminationReason.Timeout
            budget.cancellation() -> TerminationReason.Cancelled
            budget.stop() -> TerminationReason.BudgetExhausted
            else -> lastReason ?: TerminationReason.BudgetExhausted
        }
        val stats = report(visited)
        return PolynomialTheoryExecution(
            OpenTheoryResult.Unknown(
                reason,
                stats.copy(run = stats.run.copy(timedOut = reason == TerminationReason.Timeout)),
            ),
            polyStats,
            resource = lastResource,
        )
    }

    private fun shareFor(remainingBlocks: Int): BlockBudgetShare {
        val count = remainingBlocks.coerceAtLeast(1)
        val fraction = 1.0 / count
        val blockTimeout = if (fraction < 1.0) budget.timeout.shorten(fraction) else budget.timeout
        val blockCancel = if (fraction < 1.0) budget.cancellation.shorten(fraction) else budget.cancellation
        val blockWork = remainingWork?.let { left -> if (left <= 0L) 0L else maxOf(1L, left / count) }
        val blockBudget = budget.nodeBudget?.let { parent ->
            val left = parent.allowance.decisionsLeft()
            parent.trackedChild(if (left <= 0L) 0L else maxOf(1L, left / count))
        }
        val blockCandidates = shareFiniteLimit(remainingCandidates, count)
        val blockMoves = shareFiniteLimit(remainingMoves, count)
        return BlockBudgetShare(blockTimeout, blockCancel, blockWork, blockBudget, blockCandidates, blockMoves)
    }

    private fun runBlock(blockIndex: Int, remainingBlocks: Int): Boolean {
        val share = shareFor(remainingBlocks)
        val execution = solveBlock(blocks[blockIndex], share)
        searchStats = searchStats.mergedWith(execution.result.stats)
        polyStats = mergePolynomialStats(polyStats, execution.stats)
        remainingWork = remainingWork?.let { (it - execution.stats.workSpent).coerceAtLeast(0L) }
        deductFiniteAllowances(execution.result, share)
        return when (val verdict = execution.result) {
            is OpenTheoryResult.Unsat -> {
                outcomes[blockIndex] = "UNSAT"
                true
            }

            is OpenTheoryResult.Sat -> {
                outcomes[blockIndex] = "SAT"
                solvedPoints[blockIndex] = verdict.assignment
                false
            }

            is OpenTheoryResult.Unknown -> {
                outcomes[blockIndex] = "UNKNOWN"
                lastReason = verdict.reason
                if (execution.resource != null) lastResource = execution.resource
                false
            }
        }
    }

    private fun deductFiniteAllowances(verdict: OpenTheoryResult, share: BlockBudgetShare) {
        if (remainingCandidates < Long.MAX_VALUE) {
            val nodes = verdict.stats.search.nodes.sum.toLong()
            val used = maxOf(nodes, if (verdict is OpenTheoryResult.Unknown) share.maximumCandidates else 1L)
            remainingCandidates = (remainingCandidates - minOf(used, share.maximumCandidates)).coerceAtLeast(0L)
        }
        if (remainingMoves < Long.MAX_VALUE) {
            val moves = verdict.stats.ls.moves.sum.toLong()
            val used = maxOf(moves, if (verdict is OpenTheoryResult.Unknown) share.maximumMoves else 0L)
            remainingMoves = (remainingMoves - minOf(used, share.maximumMoves)).coerceAtLeast(0L)
        }
    }

    private fun shareFiniteLimit(remaining: Long, count: Int): Long = when {
        remaining == Long.MAX_VALUE -> Long.MAX_VALUE
        remaining <= 0L -> 0L
        else -> maxOf(1L, remaining / count)
    }

    private fun budgetExhausted(): Boolean {
        val backtrackSpent = !budget.usesBacktrack ||
            (budget.maximumCandidates < Long.MAX_VALUE && remainingCandidates <= 0L)
        val localSearchSpent = !budget.usesLocalSearch ||
            (budget.maximumMoves < Long.MAX_VALUE && remainingMoves <= 0L)
        val strategyExhausted = (budget.usesBacktrack || budget.usesLocalSearch) &&
            backtrackSpent && localSearchSpent
        return budget.stop() ||
            remainingWork?.let { it <= 0L } == true ||
            budget.nodeBudget?.allowance?.exhausted() == true ||
            strategyExhausted
    }

    private fun report(outcomeCount: Int): SolveStats {
        val elapsed = started.elapsedNow().inWholeMilliseconds
        val raw = searchStats.copy(run = searchStats.run.copy(wallMs = elapsed))
        return finalizeStats(raw, outcomes.take(outcomeCount))
    }
}

private fun solvePolynomialBlock(
    block: IndependentSourceProjection,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(block, params, share, engine, cores, blockStop)?.let { return it }
    val plan = blockModel.preparePolynomialExecutionPlan(projections = block.selection, cancellation = blockStop)
    if (plan.execution !is PreparedExecution.Polynomial) {
        val reason = blockIncompleteReason(share, blockStop, TerminationReason.Unsupported)
        return PolynomialTheoryExecution(OpenTheoryResult.Unknown(reason, SolveStats.EMPTY), PolynomialTheoryStats())
    }
    return OpenTheoryPipeline.execute(plan.polynomialRequest(), params.forBlock(share), engine, cores)
}

private fun solveNonlinearIntegerBlock(
    block: IndependentSourceProjection,
    params: NonlinearIntegerTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(block, params.polynomial, share, engine, cores, blockStop)?.let { return it }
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
            return OpenTheoryPipeline.execute(plan.polynomialRequest(), blockPoly, engine, cores)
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
        )

        is PreparedExecution.Polynomial -> OpenTheoryPipeline.execute(
            plan.polynomialRequest(),
            blockPoly,
            engine,
            cores,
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
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val result = when {
        execution.ownership.theoryPipeline == ProblemPipeline.FINITE_CP &&
            blockModel.numRealVars == 0 &&
            engine != FiniteEngine.LOCAL_SEARCH &&
            engine != FiniteEngine.ALNS &&
            plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable ->
            solvePolynomialFiniteBlock(block.selection, params.strategy.backtrack, share)

        execution.ownership.theoryPipeline == ProblemPipeline.EXACT_LRA ||
            execution.ownership.theoryPipeline == ProblemPipeline.EXACT_LIRA -> {
            val request = OpenTheoryRequest(blockModel, null, componentPlan = execution.ownership)
            val theoryParams = blockTheoryParams(params, share, engine)
            val satisfied = OpenTheoryPipeline.execute(request, theoryParams, engine, cores)
                as OpenTheoryExecution.Satisfy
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

private fun tryLinearOrFiniteBlock(
    block: IndependentSourceProjection,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    blockStop: ExecutionControl,
): PolynomialTheoryExecution? {
    val blockModel = block.selection.problem
    if (blockModel.requiresPolynomialCompletion(block.selection)) return null
    val prepStop = ExecutionControl { blockStop() }
    val selected = blockModel.componentPlan(block.selection, cancellation = prepStop)
    if (prepStop() || selected.encodingDecline == EncoderDecline.RESOURCE) return null
    if (selected.theoryPipeline == ProblemPipeline.FINITE_CP &&
        blockModel.numRealVars == 0 &&
        engine != FiniteEngine.LOCAL_SEARCH &&
        engine != FiniteEngine.ALNS
    ) {
        val prepared = blockModel.preparedWithComponents(selected)
        if (prepared.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable) {
            val verdict = solvePolynomialFiniteBlock(block.selection, params.strategy.backtrack, share)
            return PolynomialTheoryExecution(verdict, PolynomialTheoryStats())
        }
    }
    if (selected.theoryPipeline == ProblemPipeline.EXACT_LRA ||
        selected.theoryPipeline == ProblemPipeline.EXACT_LIRA
    ) {
        val request = OpenTheoryRequest(blockModel, null, componentPlan = selected)
        if (request.preparedPlan.capabilities.admission(engine, ExecutionOperation.SATISFY).runnable) {
            val theoryParams = blockTheoryParams(params, share, engine)
            val result = OpenTheoryPipeline.execute(request, theoryParams, engine, cores)
                as OpenTheoryExecution.Satisfy
            return PolynomialTheoryExecution(result.result, PolynomialTheoryStats())
        }
    }
    return null
}

private fun solvePolynomialFiniteBlock(
    selection: PreparedFactorProjections,
    backtrack: BacktrackParams,
    share: BlockBudgetShare,
): OpenTheoryResult {
    val stop = share.timeout.withAccounting(share.cancellation) or share.cancellation or backtrack.cancellation
    val result = try {
        if (stop()) {
            return OpenTheoryResult.Unknown(
                blockIncompleteReason(share, stop, TerminationReason.Cancelled, backtrack.cancellation),
                SolveStats.EMPTY,
            )
        }
        val solveContext = LpSolveContext.forProblem(
            selection.problem,
            selection.problem.semantics.relaxesFeasibility,
        )
        BacktrackSolver(selection.problem.bake(selection, stop), solveContext).solve(
            backtrack.copy(
                maxDecisions = minOf(backtrack.maxDecisions, share.maximumCandidates),
                maxInstructions = backtrack.maxInstructions?.let { minOf(it, share.maximumCandidates) },
                nodeBudget = share.nodeBudget,
                cancellation = stop,
            ),
        )
    } catch (_: CancellationException) {
        return OpenTheoryResult.Unknown(
            blockIncompleteReason(share, stop, TerminationReason.Cancelled, backtrack.cancellation),
            SolveStats.EMPTY,
        )
    }
    return when (result) {
        is SolveResult.Sat -> OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(result.assignment), result.stats)
        is SolveResult.Unsat -> OpenTheoryResult.Unsat(result.stats)
        is SolveResult.Unknown -> OpenTheoryResult.Unknown(result.reason, result.stats)
    }
}

private fun PolynomialTheoryParams.forBlock(share: BlockBudgetShare): PolynomialTheoryParams = copy(
    maximumWork = share.maximumWork,
    timeout = share.timeout,
    cancellation = share.cancellation,
    strategy = strategy.copy(
        backtrack = strategy.backtrack.copy(
            maxDecisions = minOf(strategy.backtrack.maxDecisions, share.maximumCandidates),
            maxInstructions = strategy.backtrack.maxInstructions?.let { minOf(it, share.maximumCandidates) },
            nodeBudget = share.nodeBudget,
        ),
        localSearch = strategy.localSearch.copy(
            maxFlips = minOf(strategy.localSearch.maxFlips, share.maximumMoves),
            maxInstructions = strategy.localSearch.maxInstructions?.let { minOf(it, share.maximumMoves) },
            nodeBudget = share.nodeBudget,
        ),
    ),
)

private fun FiniteEngine.usesBacktrack(): Boolean =
    this == FiniteEngine.BACKTRACK || this == FiniteEngine.FIXED || this == FiniteEngine.MIXED

private fun FiniteEngine.usesLocalSearch(): Boolean =
    this == FiniteEngine.LOCAL_SEARCH || this == FiniteEngine.ALNS || this == FiniteEngine.MIXED

private fun PolynomialTheoryParams.activeBacktrackCap(engine: FiniteEngine): Long =
    if (engine.usesBacktrack()) {
        minOf(strategy.backtrack.maxDecisions, strategy.backtrack.maxInstructions ?: Long.MAX_VALUE)
    } else {
        Long.MAX_VALUE
    }

private fun PolynomialTheoryParams.activeLocalSearchCap(engine: FiniteEngine): Long =
    if (engine.usesLocalSearch()) {
        minOf(strategy.localSearch.maxFlips, strategy.localSearch.maxInstructions ?: Long.MAX_VALUE)
    } else {
        Long.MAX_VALUE
    }

private fun engineCancellation(params: PolynomialTheoryParams, engine: FiniteEngine): ExecutionControl = when (engine) {
    FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> params.strategy.backtrack.cancellation
    FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> params.strategy.localSearch.cancellation
    FiniteEngine.MIXED -> ExecutionControl.Never
}

private fun blockTheoryParams(
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
): TheoryParams = TheoryParams(
    maxDecisions = minOf(params.activeBacktrackCap(engine), share.maximumCandidates),
    timeout = share.timeout,
    cancellation = share.cancellation or engineCancellation(params, engine),
    nodeBudget = share.nodeBudget,
    alnsIterations = params.strategy.alnsIterations,
    randomSeed = params.strategy.backtrack.randomSeed ?: params.strategy.localSearch.randomSeed ?: 0L,
    maxFlips = minOf(params.activeLocalSearchCap(engine), share.maximumMoves),
    maxInstructions = if (engine.usesLocalSearch()) {
        params.strategy.localSearch.maxInstructions?.let { minOf(it, share.maximumMoves) }
    } else {
        null
    },
)

private fun blockIncompleteReason(
    share: BlockBudgetShare,
    blockStop: ExecutionControl,
    fallback: TerminationReason,
    engineStop: ExecutionControl = ExecutionControl.Never,
): TerminationReason = when {
    share.timeout() -> TerminationReason.Timeout
    share.cancellation() || engineStop() -> TerminationReason.Cancelled
    blockStop() -> TerminationReason.BudgetExhausted
    else -> fallback
}

private fun assemblePolynomialWitness(
    request: PolynomialTheoryRequest,
    model: Problem,
    witness: SourceCoordinateWitness,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
): OpenTheoryAssignment? {
    val algebraicReals = List(model.numRealVars) { id -> witness.real(id).toAlgebraicReal() }
    val rawSample = Sample(
        BooleanArray(model.numBoolVars) { witness.boolValue(it) },
        LongArray(model.numIntVars) { witness.integer(it).toString().toLong() },
        DoubleArray(model.numRealVars) { algebraicReals[it].approximateDouble },
        algebraicReals = algebraicReals,
    )
    val sample = request.reconstructSource(rawSample, params, verification) ?: return null
    val source = request.problem
    val assignment = ExactNraAssignment(
        BooleanArray(source.sourceBoolCount) { sample.boolValue(it) },
        List(source.sourceRealCount) { requireNotNull(sample.algebraicReals)[it] },
    )
    val exact = OpenTheoryAssignment.ExactNra(assignment)
    val sharedSource = request.resolvedModel().source
    return if (sharedSource.numIntVars == 0) {
        exact
    } else {
        OpenTheoryAssignment.Rebuilt(
            exact,
            assignment.bools,
            Array(sharedSource.numIntVars) { bigIntOf(sample.intValue(it)) },
        )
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

private fun SourceRealCoordinate.toAlgebraicReal(): AlgebraicReal = algebraic ?: run {
    val value = requireNotNull(rational) { "real coordinate requires an algebraic or rational value" }
    AlgebraicReal(
        RationalPolynomial(listOf(value.negated(), BigFraction.ONE)),
        1,
        RationalInterval(value, value),
    )
}

private fun mergePolynomialStats(
    left: PolynomialTheoryStats,
    right: PolynomialTheoryStats,
): PolynomialTheoryStats {
    fun mergeOptional(a: Long?, b: Long?): Long? =
        if (a == null && b == null) null else saturatedAdd(a ?: 0L, b ?: 0L)
    return PolynomialTheoryStats(
        projectedPolynomials = saturatedAdd(left.projectedPolynomials, right.projectedPolynomials),
        liftedCells = saturatedAdd(left.liftedCells, right.liftedCells),
        workSpent = saturatedAdd(left.workSpent, right.workSpent),
        dyadicAttempts = mergeOptional(left.dyadicAttempts, right.dyadicAttempts),
        dyadicBases = mergeOptional(left.dyadicBases, right.dyadicBases),
        coupledWorkDeclines = mergeOptional(left.coupledWorkDeclines, right.coupledWorkDeclines),
        dyadicPreExtractionDeclines = mergeOptional(
            left.dyadicPreExtractionDeclines,
            right.dyadicPreExtractionDeclines,
        ),
    )
}
