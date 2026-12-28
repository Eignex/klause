package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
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
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.joinIndependentWitnesses
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.plan.requiresPolynomialCompletion
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.withComponents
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

internal val PolynomialStrategyParams.hasNoAssumptions: Boolean
    get() = assumptions.hasNoPinsOrDeductions() &&
        backtrack.assumptions.hasNoPinsOrDeductions() &&
        localSearch.assumptions.hasNoPinsOrDeductions()

internal val PolynomialStrategyParams.supportsBlockDecomposition: Boolean
    get() = hasNoAssumptions &&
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

@Suppress("LongParameterList")
internal fun executePolynomialWithBlocks(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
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
            solvePolynomialBlocks(request, layout, params, engine, cores, tuning)?.let {
                return it.withSourceSemantics(request.preparedPlan.sourceSemantics)
            }
        }
    }
    return OpenTheoryPipeline.execute(
        request, params, engine, cores, tuning.bnb, tuning.localSearch, tuning.backtrack, tuning.lpEngine,
    )
}

@Suppress("LongParameterList")
private fun solvePolynomialBlocks(
    request: PolynomialTheoryRequest,
    layout: IndependentLayout,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
): PolynomialTheoryExecution? {
    val model = layout.selection.problem
    if (model !== request.resolvedModel().source) return null
    return solveIndependentBlocks(
        layout,
        params,
        engine,
        params.strategy.backtrack.nodeBudget ?: params.strategy.localSearch.nodeBudget,
        params.activeBacktrackCap(engine),
        params.activeLocalSearchCap(engine),
        preparationStats = { request.preparationStats(it) },
        solveBlock = { block, share -> solvePolynomialBlock(block, params, share, engine, cores, tuning) },
        assembleWitness = { witness, workLeft ->
            val scope = QuadraticNativeScope(
                params.copy(
                    maximumWork = workLeft,
                    cancellation = params.cancellation or engineCancellation(params, engine),
                ),
                concurrent = false,
            )
            val published = assemblePolynomialWitness(request, model, witness, params, scope.polynomial, tuning)
            published to scope.polynomialStats
        },
    )
}

// Solves the blocks of [layout] smallest first under shares of one budget and joins their witnesses, or returns null
// when the source has to be solved whole.
@Suppress("LongParameterList")
internal fun solveIndependentBlocks(
    layout: IndependentLayout,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    nodeBudget: NodeBudget?,
    maximumCandidates: Long,
    maximumMoves: Long,
    preparationStats: (SolveStats) -> SolveStats = { it },
    solveBlock: (IndependentSourceProjection, BlockBudgetShare) -> PolynomialTheoryExecution,
    assembleWitness: (SourceCoordinateWitness, Long?) -> Pair<OpenTheoryAssignment?, PolynomialTheoryStats>,
): PolynomialTheoryExecution? {
    val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    val model = layout.selection.problem
    val unusedStatus = checkUnusedVariableDomains(model)
    if (unusedStatus == UnusedDomainStatus.INVALID) return null
    if (unusedStatus == UnusedDomainStatus.EMPTY) {
        val stats = preparationStats(SolveStats.EMPTY).withComponents(layout.stats)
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
        nodeBudget = nodeBudget,
        maximumCandidates = maximumCandidates,
        maximumMoves = maximumMoves,
        usesBacktrack = engine.usesBacktrack(),
        usesLocalSearch = engine.usesLocalSearch(),
    )
    return PolynomialBlockRunner(
        model = model,
        blocks = blocks,
        budget = budget,
        solveBlock = solveBlock,
        assembleWitness = assembleWitness,
        finalizeStats = { raw, outcomes ->
            preparationStats(raw).withComponents(layout.stats.copy(outcomes = outcomes))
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

internal class BlockBudgetShare(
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
    tuning: EngineTuning,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(block, params, share, engine, cores, blockStop, tuning)?.let { return it }
    val plan = blockModel.preparePolynomialExecutionPlan(projections = block.selection, cancellation = blockStop)
    if (plan.execution !is PreparedExecution.Polynomial) return unsupportedBlock(share, blockStop)
    return OpenTheoryPipeline.execute(
        plan.polynomialRequest(), params.forBlock(share), engine, cores,
        tuning.bnb, tuning.localSearch, tuning.backtrack, tuning.lpEngine,
    )
}

internal fun unsupportedBlock(share: BlockBudgetShare, blockStop: ExecutionControl) = PolynomialTheoryExecution(
    OpenTheoryResult.Unknown(
        blockIncompleteReason(share, blockStop, TerminationReason.Unsupported),
        SolveStats.EMPTY,
    ),
    PolynomialTheoryStats(),
)

@Suppress("LongParameterList")
internal fun tryLinearOrFiniteBlock(
    block: IndependentSourceProjection,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    blockStop: ExecutionControl,
    tuning: EngineTuning,
): PolynomialTheoryExecution? {
    val blockModel = block.selection.problem
    if (blockModel.requiresPolynomialCompletion(block.selection)) return null
    val prepStop = ExecutionControl { blockStop() }
    val selected = blockModel.componentPlan(block.selection, cancellation = prepStop)
    if (prepStop() || selected.encodingDecline == EncoderDecline.RESOURCE) return null
    return solveLinearBlock(block, selected, params, share, engine, cores, tuning) {
        blockModel.preparedWithComponents(selected)
    }
}

// Solves a block that [ownership] assigns whole to finite search or to a linear theory, or returns null when that
// route does not admit [engine].
@Suppress("LongParameterList")
internal fun solveLinearBlock(
    block: IndependentSourceProjection,
    ownership: ComponentPlan,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
    finitePlan: () -> PreparedSourcePlan,
): PolynomialTheoryExecution? {
    val blockModel = block.selection.problem
    val result = when (ownership.theoryPipeline) {
        ProblemPipeline.FINITE_CP -> {
            if (blockModel.numRealVars != 0 || engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS ||
                !finitePlan().capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable
            ) {
                return null
            }
            solvePolynomialFiniteBlock(block.selection, params.strategy.backtrack, share, tuning.backtrack, tuning.lp)
        }

        ProblemPipeline.EXACT_LRA, ProblemPipeline.EXACT_LIRA -> {
            val request = OpenTheoryRequest(blockModel, null, componentPlan = ownership)
            if (!request.preparedPlan.capabilities.admission(engine, ExecutionOperation.SATISFY).runnable) return null
            val execution = OpenTheoryPipeline.execute(
                request, blockTheoryParams(params, share, engine), engine, cores, null, tuning.bnb,
                tuning.localSearch, tuning.backtrack, tuning.lp,
            )
            (execution as OpenTheoryExecution.Satisfy).result
        }

        else -> return null
    }
    return PolynomialTheoryExecution(result, PolynomialTheoryStats())
}

private fun solvePolynomialFiniteBlock(
    selection: PreparedFactorProjections,
    backtrack: BacktrackParams,
    share: BlockBudgetShare,
    backtrackTuning: BacktrackTuning,
    lpTuning: LpTuning,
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
            lpTuning.engine,
        )
        BacktrackSolver(
            selection.problem.bake(selection, stop), solveContext, tuning = backtrackTuning, lpTuning = lpTuning,
        ).solve(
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

internal fun PolynomialTheoryParams.forBlock(share: BlockBudgetShare): PolynomialTheoryParams = copy(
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

internal fun FiniteEngine.usesBacktrack(): Boolean =
    this == FiniteEngine.BACKTRACK || this == FiniteEngine.FIXED || this == FiniteEngine.MIXED

internal fun FiniteEngine.usesLocalSearch(): Boolean =
    this == FiniteEngine.LOCAL_SEARCH || this == FiniteEngine.ALNS || this == FiniteEngine.MIXED

internal fun PolynomialTheoryParams.activeBacktrackCap(engine: FiniteEngine): Long =
    if (engine.usesBacktrack()) {
        minOf(strategy.backtrack.maxDecisions, strategy.backtrack.maxInstructions ?: Long.MAX_VALUE)
    } else {
        Long.MAX_VALUE
    }

internal fun PolynomialTheoryParams.activeLocalSearchCap(engine: FiniteEngine): Long =
    if (engine.usesLocalSearch()) {
        minOf(strategy.localSearch.maxFlips, strategy.localSearch.maxInstructions ?: Long.MAX_VALUE)
    } else {
        Long.MAX_VALUE
    }

internal fun engineCancellation(
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
): ExecutionControl = when (engine) {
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
    tuning: EngineTuning,
): OpenTheoryAssignment? {
    val algebraicReals = List(model.numRealVars) { id -> witness.real(id).toAlgebraicReal() }
    val rawSample = Sample(
        BooleanArray(model.numBoolVars) { witness.boolValue(it) },
        LongArray(model.numIntVars) { witness.integer(it).toString().toLong() },
        DoubleArray(model.numRealVars) { algebraicReals[it].approximateDouble },
        algebraicReals = algebraicReals,
    )
    val sample = request.reconstructSource(rawSample, params, verification, tuning.bnb, tuning.lpEngine)
        ?: return null
    return request.publishedAssignment(sample)
}

// The source assignment of a reconstructed [sample]: its declared Boolean and real columns, with the integer columns
// beside them when the source has any.
internal fun PolynomialTheoryRequest.publishedAssignment(sample: Sample): OpenTheoryAssignment {
    val assignment = ExactNraAssignment(
        BooleanArray(problem.sourceBoolCount) { sample.boolValue(it) },
        List(problem.sourceRealCount) { requireNotNull(sample.algebraicReals)[it] },
    )
    val exact = OpenTheoryAssignment.ExactNra(assignment)
    val integers = resolvedModel().source.numIntVars
    if (integers == 0) return exact
    return OpenTheoryAssignment.Rebuilt(exact, assignment.bools, Array(integers) { bigIntOf(sample.intValue(it)) })
}

internal fun SourceRealCoordinate.toAlgebraicReal(): AlgebraicReal = algebraic ?: run {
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
