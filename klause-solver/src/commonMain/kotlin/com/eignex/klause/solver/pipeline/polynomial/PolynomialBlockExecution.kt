package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.ir.Problem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.BlockComposer
import com.eignex.klause.solver.execution.BlockTurn
import com.eignex.klause.solver.execution.blockTurn
import com.eignex.klause.solver.execution.joinIndependentWitnesses
import com.eignex.klause.solver.execution.restrictedTo
import com.eignex.klause.solver.execution.smallestFirst
import com.eignex.klause.solver.open.ExactNraAssignment
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.SourceRealCoordinate
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.solveFiniteBlock
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.extractGroupLayout
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.projectGroups
import com.eignex.klause.solver.plan.requiresPolynomialCompletion
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.theory.OpenTheoryRequest
import com.eignex.klause.solver.theory.PolynomialStrategyParams
import com.eignex.klause.solver.theory.PolynomialTheoryExecution
import com.eignex.klause.solver.theory.PolynomialTheoryParams
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.solver.theory.PolynomialTheoryResource
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.solver.theory.SharedAllowance
import com.eignex.klause.solver.theory.polynomialRequest
import com.eignex.klause.solver.theory.resolvedModel
import com.eignex.klause.solver.theory.withSourceSemantics
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceSolveArm
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.withComponents
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.approximateDouble
import com.eignex.klause.util.real.RationalInterval
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.saturatedAdd

internal val PolynomialStrategyParams.hasNoAssumptions: Boolean
    get() = assumptions.hasNoPinsOrDeductions() &&
        backtrack.assumptions.hasNoPinsOrDeductions() &&
        localSearch.assumptions.hasNoPinsOrDeductions()

internal val PolynomialStrategyParams.supportsBlockDecomposition: Boolean
    get() = hasNoAssumptions &&
        backtrack.componentFactory == null &&
        backtrack.toleranceCheck == null &&
        backtrack.clauseExchange == null &&
        backtrack.relaxation?.exchangesExternalState != true &&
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
    sourceArms: List<SourceSolveArm> = emptyList(),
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
            solvePolynomialBlocks(request, layout, params, engine, cores, tuning, sourceArms)?.let {
                return it.withSourceSemantics(request.preparedPlan.sourceSemantics)
            }
        }
    }
    return OpenTheoryPipeline.execute(
        request, params, engine, cores, tuning, sourceArms,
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
    sourceArms: List<SourceSolveArm>,
): PolynomialTheoryExecution? {
    val model = layout.selection.problem
    if (model !== request.resolvedModel().source) return null
    return solveIndependentBlocks(
        layout,
        params,
        engine,
        params.strategy.nodeBudget,
        params.activeBacktrackCap(engine),
        params.activeLocalSearchCap(engine),
        preparationStats = { request.preparationStats(it) },
        sourceArms = sourceArms,
        solveBlock = { block, share, arms ->
            solvePolynomialBlock(block, params, share, engine, cores, tuning, arms)
        },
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
    sourceArms: List<SourceSolveArm> = emptyList(),
    solveBlock: (IndependentSourceProjection, BlockBudgetShare, List<SourceSolveArm>) -> PolynomialTheoryExecution,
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
    val divisionStop = stop or engineStop
    val budget = BlockBudget(
        stop = divisionStop,
        timeout = params.timeout,
        cancellation = params.cancellation or engineStop,
        maximumWork = params.maximumWork,
        nodeBudget = nodeBudget,
        maximumCandidates = maximumCandidates,
        maximumMoves = maximumMoves,
        maximumInstructions = if (engine.usesLocalSearch) params.strategy.localSearch.maxInstructions else null,
        engine = engine,
    )
    var polynomial = PolynomialTheoryStats()
    var resource: PolynomialTheoryResource? = null
    fun unknownExecution(stats: SolveStats, fallbackReason: TerminationReason? = null): PolynomialTheoryExecution {
        val reason = when {
            budget.timeout() -> TerminationReason.Timeout
            budget.cancellation() -> TerminationReason.Cancelled
            budget.stop() -> TerminationReason.BudgetExhausted
            else -> fallbackReason ?: TerminationReason.BudgetExhausted
        }
        return PolynomialTheoryExecution(
            OpenTheoryResult.Unknown(
                reason,
                stats.copy(run = stats.run.copy(timedOut = reason == TerminationReason.Timeout)),
            ),
            polynomial,
            resource = resource,
        )
    }
    if (budget.exhausted()) {
        return unknownExecution(preparationStats(SolveStats.EMPTY).withComponents(layout.stats))
    }
    val groupLayout = layout.selection.extractGroupLayout(layout.groups, divisionStop) ?: return if (budget.stop()) {
        unknownExecution(preparationStats(SolveStats.EMPTY).withComponents(layout.stats))
    } else {
        null
    }
    val prepared = preparePolynomialGroups(
        model, layout.selection, groupLayout.groups, allowRefutation = !engine.isWitnessOnly, stop = divisionStop,
    )
    val directOutcomes = when {
        prepared.directCount == 0 -> emptyList()
        groupLayout.groups.size <= POLYNOMIAL_MAX_INDIVIDUAL_OUTCOMES -> List(prepared.directCount) { "SAT" }
        else -> listOf("SAT")
    }
    if (prepared.stopped) {
        val stats = preparationStats(SolveStats.EMPTY)
            .withComponents(layout.stats.copy(outcomes = directOutcomes))
        return unknownExecution(stats)
    }
    if (prepared.refuted) {
        val stats = preparationStats(SolveStats.EMPTY)
            .withComponents(layout.stats.copy(outcomes = directOutcomes + "UNSAT"))
        return PolynomialTheoryExecution(OpenTheoryResult.Unsat(stats), polynomial)
    }
    if (prepared.directCount == 0 && prepared.batchedCount == 0 && prepared.groups.size < 2) return null
    val projected = layout.selection.projectGroups(prepared.groups, divisionStop) ?: return if (budget.stop()) {
        val stats = preparationStats(SolveStats.EMPTY)
            .withComponents(layout.stats.copy(outcomes = directOutcomes))
        unknownExecution(stats)
    } else {
        null
    }
    val blocks = if (prepared.batchedCount == 0) {
        projected.smallestFirst()
    } else {
        projected.take(prepared.batchedCount) + projected.drop(prepared.batchedCount).smallestFirst()
    }
    val blockArms = if (blocks.isEmpty()) emptyList() else sourceArms.restrictedTo(blocks, divisionStop)
    val composer = BlockComposer(blocks)
    fun report(): SolveStats = preparationStats(composer.stats())
        .withComponents(layout.stats.copy(outcomes = directOutcomes + composer.outcomes))
    fun turn(index: Int, remaining: Int): BlockTurn {
        val share = budget.share(remaining)
        val execution = solveBlock(blocks[index], share, blockArms[index])
        polynomial = mergePolynomialStats(polynomial, execution.stats)
        budget.debit(execution, share)
        if (execution.result is OpenTheoryResult.Unknown) resource = execution.resource ?: resource
        return execution.result.blockTurn()
    }
    val refuted = composer.passes(budget::exhausted, ::turn)
    if (refuted) return PolynomialTheoryExecution(OpenTheoryResult.Unsat(report()), polynomial)
    if (composer.undecided.isEmpty() && !budget.stop()) {
        val joined = joinIndependentWitnesses(
            model, composer.points, ExecutionControl { budget.stop() }, prepared.directWitness,
        )
        if (joined != null && !budget.stop()) {
            val (published, verification) = assembleWitness(joined, budget.workLeft)
            polynomial = mergePolynomialStats(polynomial, verification)
            if (published != null && !budget.stop()) {
                return PolynomialTheoryExecution(OpenTheoryResult.Sat(published, report()), polynomial)
            }
        }
    }
    return unknownExecution(report(), composer.reason)
}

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

internal class BlockBudgetShare(
    val timeout: ExecutionControl,
    val cancellation: ExecutionControl,
    val maximumWork: Long?,
    val nodeBudget: NodeBudget?,
    val maximumCandidates: Long,
    val maximumMoves: Long,
    val maximumInstructions: Long? = null,
)

@Suppress("LongParameterList")
private class BlockBudget(
    val stop: ExecutionControl,
    val timeout: ExecutionControl,
    val cancellation: ExecutionControl,
    maximumWork: Long?,
    private val nodeBudget: NodeBudget?,
    maximumCandidates: Long,
    maximumMoves: Long,
    maximumInstructions: Long?,
    private val engine: FiniteEngine,
) {
    private val work = maximumWork?.let(::SharedAllowance)
    private val candidates = SharedAllowance(maximumCandidates)
    private val moves = SharedAllowance(maximumMoves)
    private val instructions = maximumInstructions?.let(::SharedAllowance)

    val workLeft: Long? get() = work?.left

    fun share(parts: Int): BlockBudgetShare {
        fun ExecutionControl.part() = if (parts > 1) shorten(1.0 / parts) else this
        return BlockBudgetShare(
            timeout.part(),
            cancellation.part(),
            work?.share(parts),
            nodeBudget?.let { parent ->
                val left = parent.allowance.decisionsLeft()
                parent.trackedChild(if (left <= 0L) 0L else maxOf(1L, left / parts))
            },
            candidates.share(parts),
            moves.share(parts),
            instructions?.share(parts),
        )
    }

    fun debit(execution: PolynomialTheoryExecution, share: BlockBudgetShare) {
        val stats = execution.result.stats
        val undecided = execution.result is OpenTheoryResult.Unknown
        val nodes = maxOf(stats.search.nodes.sum.toLong(), if (undecided) share.maximumCandidates else 1L)
        val lsMoves = stats.ls.moves.sum.toLong()
        val flips = maxOf(lsMoves, if (undecided) share.maximumMoves else 0L)
        work?.debit(execution.stats.workSpent)
        candidates.debit(minOf(nodes, share.maximumCandidates))
        moves.debit(minOf(flips, share.maximumMoves))
        share.maximumInstructions?.let { granted ->
            val spent = maxOf(lsMoves, if (undecided) granted else 0L)
            instructions?.debit(minOf(spent, granted))
        }
    }

    fun exhausted(): Boolean {
        val usesBacktrack = !engine.isWitnessOnly
        val lsSpent = moves.left <= 0L || instructions?.let { it.left <= 0L } == true
        val strategySpent = (usesBacktrack || engine.usesLocalSearch) &&
            (!usesBacktrack || candidates.left <= 0L) && (!engine.usesLocalSearch || lsSpent)
        return stop() || workLeft?.let { it <= 0L } == true ||
            nodeBudget?.allowance?.exhausted() == true || strategySpent
    }
}

@Suppress("LongParameterList")
private fun solvePolynomialBlock(
    block: IndependentSourceProjection,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
    sourceArms: List<SourceSolveArm>,
): PolynomialTheoryExecution {
    val blockModel = block.selection.problem
    val blockStop = share.timeout.withAccounting(share.cancellation) or share.cancellation
    tryLinearOrFiniteBlock(block, params, share, engine, cores, blockStop, tuning, sourceArms)?.let { return it }
    val plan = blockModel.preparePolynomialExecutionPlan(projections = block.selection, cancellation = blockStop)
    if (plan.execution !is PreparedExecution.Polynomial) return unsupportedBlock(share, blockStop)
    return OpenTheoryPipeline.execute(
        plan.polynomialRequest(), params.forBlock(share), engine, cores,
        tuning, sourceArms,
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
    sourceArms: List<SourceSolveArm>,
): PolynomialTheoryExecution? {
    val blockModel = block.selection.problem
    if (blockModel.requiresPolynomialCompletion(block.selection)) return null
    val prepStop = ExecutionControl { blockStop() }
    val selected = blockModel.componentPlan(block.selection, cancellation = prepStop)
    if (prepStop() || selected.encodingDecline == EncoderDecline.RESOURCE) return null
    return solveLinearBlock(block, selected, params, share, engine, cores, tuning, sourceArms) {
        blockModel.preparedWithComponents(selected)
    }
}

// Solves a block that [ownership] assigns whole to finite search or to a linear theory, or returns null when that
// route does not admit [engine]. Finite search runs alone here, without the arms of the source.
@Suppress("LongParameterList")
internal fun solveLinearBlock(
    block: IndependentSourceProjection,
    ownership: ComponentPlan,
    params: PolynomialTheoryParams,
    share: BlockBudgetShare,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
    sourceArms: List<SourceSolveArm>,
    finitePlan: () -> PreparedSourcePlan,
): PolynomialTheoryExecution? {
    val blockModel = block.selection.problem
    val result = when (ownership.theoryPipeline) {
        ProblemPipeline.FINITE_CP -> {
            if (blockModel.numRealVars != 0 || engine.isWitnessOnly ||
                !finitePlan().capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable
            ) {
                return null
            }
            solvePolynomialFiniteBlock(block.selection, params.strategy.backtrack, share, tuning)
        }

        ProblemPipeline.EXACT_LRA, ProblemPipeline.EXACT_LIRA -> {
            val request = OpenTheoryRequest(blockModel, null, componentPlan = ownership)
            if (!request.preparedPlan.capabilities.admission(engine, ExecutionOperation.SATISFY).runnable) return null
            val execution = OpenTheoryPipeline.execute(
                request, blockTheoryParams(params, share, engine), engine, cores, null, tuning, sourceArms,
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
    tuning: EngineTuning,
): OpenTheoryResult {
    val stop = share.timeout.withAccounting(share.cancellation) or share.cancellation or backtrack.cancellation
    return solveFiniteBlock(selection, backtrack.copy(
        maxDecisions = minOf(backtrack.maxDecisions, share.maximumCandidates),
        maxInstructions = backtrack.maxInstructions?.let { minOf(it, share.maximumCandidates) },
        nodeBudget = share.nodeBudget,
        cancellation = stop,
    ), tuning) { blockIncompleteReason(share, stop, TerminationReason.Cancelled, backtrack.cancellation) }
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
            maxInstructions = share.maximumInstructions,
            nodeBudget = share.nodeBudget,
        ),
    ),
)

internal fun PolynomialTheoryParams.activeBacktrackCap(engine: FiniteEngine): Long =
    if (engine.isWitnessOnly) Long.MAX_VALUE else strategy.backtrack.decisionLimit

internal fun PolynomialTheoryParams.activeLocalSearchCap(engine: FiniteEngine): Long =
    if (engine.usesLocalSearch) strategy.localSearch.moveLimit else Long.MAX_VALUE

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
    maxInstructions = if (engine.usesLocalSearch) share.maximumInstructions else null,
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
    val sample = request.reconstructSource(rawSample, params, verification, tuning)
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
