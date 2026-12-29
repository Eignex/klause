package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.family
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.neighborhood.ExactNeighborhood
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCompletion
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.neighborhood.exactNeighborhoodWorker
import com.eignex.klause.solver.neighborhood.tightestBounds
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryResource
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.open.withStats
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.UnwrapSymbolicSolve
import com.eignex.klause.solver.pipeline.polynomial.buildNonlinearIntegerLocalSearchModel
import com.eignex.klause.solver.pipeline.polynomial.theoryResource
import com.eignex.klause.solver.pipeline.polynomial.unwrapSymbolicWitness
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedFactorQuadratic
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.numericalProjection
import com.eignex.klause.solver.source.satisfactionArithmetic
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnia.NonlinearIntegerParams
import com.eignex.klause.theory.qfnia.NonlinearIntegerSharedState
import com.eignex.klause.theory.qfnia.integerSeeds
import com.eignex.klause.theory.qfnia.solveNonlinearIntegers
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.theory.qfnra.followedBy
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.toLongExact
import kotlin.time.TimeSource

// Execute the original nonlinear source across integer search and exact heuristic neighborhoods.
// Heuristic failures and incomplete integer candidate exhaustion never refute the whole source.
internal fun OpenTheoryPipeline.execute(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams = NonlinearIntegerTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): PolynomialTheoryExecution = execute(request, params, engine, 1)

internal fun OpenTheoryPipeline.execute(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution = execute(request, params, engine, cores, request.satisfactionArithmetic)

internal fun OpenTheoryPipeline.execute(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    arithmetic: SourceArithmetic,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): PolynomialTheoryExecution {
    require(cores > 0)
    val projection = (request.preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection
    if (arithmetic == SourceArithmetic.NUMERICAL) {
        val numerical = request.numericalProjection
        val result = if (numerical != null && !engine.pureLocalSearch) {
            executeNumericalNonlinearInteger(numerical, params, tuning)
        } else {
            PolynomialTheoryExecution(OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY),
                PolynomialTheoryStats())
        }
        return result.withSourceSemantics(request.preparedPlan.sourceSemantics)
    }
    if (projection?.finiteOwnership != null) {
        return executeFiniteNonlinearInteger(request, projection, params, engine, tuning)
            .withSourceSemantics(request.preparedPlan.sourceSemantics)
    }
    fun run(scope: ExecutionScope?): PolynomialTheoryExecution =
        if (engine == FiniteEngine.MIXED || (engine.isWitnessOnly && cores > 1)) {
            NonlinearIntegerPortfolio(request, params, cores, engine, tuning).execute(scope)
        } else {
            NonlinearIntegerInvocation(request, params, engine, tuning = tuning, scope = scope).execute()
        }

    val execution = if (cores > 1 && !engine.isWitnessOnly) executionScope(cores, ::run) else run(null)
    return execution.withSourceSemantics(request.preparedPlan.sourceSemantics)
}

internal fun NonlinearIntegerTheoryRequest.optimizeNumerically(
    projection: FactorPolynomialProjection,
    objective: LinearObjective,
    maximize: Boolean,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    factorQuadratic: PreparedFactorQuadratic? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): OpenTheoryExecution = if (engine.pureLocalSearch) {
    incompleteOpenExecution(objective, TerminationReason.Unsupported)
        .withSourceSemantics(preparedPlan.sourceSemantics)
} else {
    optimizeNumericalNonlinearInteger(
        projection, params, objective, maximize, onAccepted, factorQuadratic, tuning,
    )
}

internal class NonlinearIntegerInvocation(
    request: NonlinearIntegerTheoryRequest,
    private val params: NonlinearIntegerTheoryParams,
    private val engine: FiniteEngine,
    private val binding: EngineInvocation = EngineInvocation(
        request.preparedPlan,
        ModelIdentity.of(request.problem),
        sourceAssumptions = params.polynomial.strategy.assumptions,
    ),
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val scope: ExecutionScope? = null,
) : ExactNeighborhoodCompletion {
    private val source = request.problem
    private val plan = request.preparedPlan
    private val polynomial = params.polynomial
    private val nodeBudget = params.nodeBudget ?: polynomial.strategy.nodeBudget
    private val started = TimeSource.Monotonic.markNow()
    private var native = QfNraStats(0, 0, 0)

    // A neighborhood pays one node per polynomial query, the price branching pays for each of its nodes, so that
    // both draw on a shared node allowance alike.
    private var neighborhoodQueries = 0L
    var resource: PolynomialTheoryResource? = null
        private set
    private var searchStats = SolveStats.EMPTY
    val nativeStats: QfNraStats get() = native
    private val external = polynomial.timeout.withAccounting(polynomial.cancellation) or polynomial.cancellation
    private val stop = external or ExecutionControl {
        polynomial.maximumWork?.let { native.workSpent >= it } == true || resource != null ||
            nodeBudget?.allowance?.exhausted() == true
    }
    private val pins: PolynomialCondition = assumptions()

    private fun assumptions(): PolynomialCondition {
        val assumptions = polynomial.strategy.assumptions
        require(assumptions.deductions.isEmpty) { "nonlinear source assumptions require explicit pins" }
        val fixed = assumptions.ints.map { (id, value) ->
            require(id in source.integerCoordinates.indices) { "nonlinear integer assumption id out of range" }
            plan.integerCoordinate(id) to BigFraction.ofLong(value)
        }.toMap()
        return PolynomialCondition(assumptions.bools, fixed, fixed)
    }

    fun execute(): PolynomialTheoryExecution {
        val moves = minOf(params.maximumMoves, polynomial.strategy.localSearch.moveLimit)
        val reason = { incompleteReason() }
        var result: OpenTheoryResult? = null
        var heuristicStats = SolveStats.EMPTY
        fun search() {
            val solved = openBnbSearch().use { bnb ->
                requireNotNull(bnb.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
            }
            result = solved.openResult(::capture)
        }
        fun walk(cap: Long) {
            if (result != null || stop()) return
            NonlinearIntegerSharedState().use { shared ->
                val seed = polynomial.strategy.localSearch.randomSeed ?: 1L
                val neighborhood = openNeighborhood(shared, seed, maximumMoves = cap)
                neighborhood.advance(stop, Long.MAX_VALUE)
                val solved = neighborhood.solveResult(reason())
                heuristicStats = heuristicStats.mergedWith(solved.stats)
                if (solved is SolveResult.Sat) result = OpenTheoryResult.Sat(capture(solved.assignment), solved.stats)
            }
        }
        fun localSearch(cap: Long) {
            if (result != null || stop()) return
            NonlinearIntegerSharedState().use { shared ->
                val seed = polynomial.strategy.localSearch.randomSeed ?: 1L
                val (lsEngine, lsParams) = buildLocalSearch(shared, seed, maximumMoves = cap)
                val solved = lsEngine.solve(lsParams, warm = null).unwrapSymbolicWitness()
                heuristicStats = heuristicStats.mergedWith(solved.stats)
                if (solved is SolveResult.Sat) {
                    result = OpenTheoryResult.Sat(capture(solved.assignment), solved.stats)
                }
            }
        }
        when (engine) {
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> search()
            FiniteEngine.LOCAL_SEARCH -> localSearch(moves)
            FiniteEngine.ALNS -> walk(minOf(moves, polynomial.strategy.alnsIterations.toLong()))
            FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
        }
        val stats = searchStats.mergedWith(heuristicStats).copy(
            run = RunStats(
                "nonlinear-integer-${engine.id}",
                started.elapsedNow().inWholeMilliseconds,
                external(),
            )
        )
        val solved = result
        val published = if (solved == null || (solved !is OpenTheoryResult.Unknown && external())) {
            OpenTheoryResult.Unknown(incompleteReason(), stats)
        } else {
            solved.withStats(stats)
        }
        return PolynomialTheoryExecution(
            published,
            PolynomialTheoryStats(
                native.projectedPolynomials,
                native.liftedCells,
                native.workSpent,
                native.dyadicAttempts,
                native.dyadicBases,
                native.coupledWorkDeclines,
                native.dyadicPreExtractionDeclines,
            ),
            resource,
        )
    }

    fun worker(strategy: ExecutionStrategy, slot: PortfolioWorkerSlot): PortfolioWorker {
        val identity = ModelIdentity.of(source)
        if (strategy == ExecutionStrategy.COMPLETE) {
            return PortfolioWorker.ofSolve(
                "${strategy.labelPrefix}+exact-nia",
                strategy.arm,
                resumable = ::openBnbSearch,
            ) { _, _ -> error("nonlinear traversal runs by slice") }
                .bindEvidence(identity)
        }
        val shared = slot.own(NonlinearIntegerSharedState())
        if (strategy == ExecutionStrategy.LOCAL_SEARCH) {
            val maxFlips = minOf(params.maximumMoves, polynomial.strategy.localSearch.maxFlips)
            val maxInstr = polynomial.strategy.localSearch.maxInstructions
            return PortfolioWorker.ofSolve(
                "${strategy.labelPrefix}+exact-nia",
                strategy.arm,
                countsInstructions = true,
                resumable = { openLocalSearch(shared, slot.seed, maxFlips, maxInstr) },
            ) { global, budget ->
                val cap = budget?.let { minOf(it, maxInstr ?: it) } ?: maxInstr
                openLocalSearch(shared, slot.seed, maxFlips, cap).use { handle ->
                    var solved: SolveResult? = null
                    while (solved == null && !handle.isDone && !global() && !stop()) {
                        solved = handle.runSlice(SliceAllowance(global, Long.MAX_VALUE, -1L, Long.MAX_VALUE))
                    }
                    solved ?: SolveResult.Unknown(incompleteReason(), handle.stats)
                }
            }.also { it.family = ArmFamily.LocalSearch }.bindEvidence(identity, provesResults = false)
        }
        return exactNeighborhoodWorker(
            "${strategy.labelPrefix}+exact-nia",
            strategy.arm,
            family = strategy.family,
            objective = null,
            lifetime = external,
            timeout = polynomial.timeout,
            exhausted = { stop() },
            open = {
                openNeighborhood(
                    shared, slot.seed,
                    maximumMoves = minOf(
                        params.maximumMoves,
                        polynomial.strategy.localSearch.maxFlips,
                        polynomial.strategy.alnsIterations.toLong(),
                    ),
                    maximumInstructions = polynomial.strategy.localSearch.maxInstructions ?: Long.MAX_VALUE,
                )
            },
        ).bindEvidence(identity, provesResults = false)
    }

    private fun openLocalSearch(
        shared: NonlinearIntegerSharedState,
        seed: Long,
        maximumMoves: Long,
        maximumInstructions: Long? = polynomial.strategy.localSearch.maxInstructions,
    ): InstructionSlicedSolve {
        val (lsEngine, lsParams) = buildLocalSearch(shared, seed, maximumMoves, maximumInstructions)
        return UnwrapSymbolicSolve(lsEngine.resumableSolve(lsParams))
    }

    private fun buildLocalSearch(
        shared: NonlinearIntegerSharedState,
        seed: Long,
        maximumMoves: Long,
        maximumInstructions: Long? = polynomial.strategy.localSearch.maxInstructions,
    ): Pair<LocalSearchEngine, com.eignex.klause.localsearch.LocalSearchParams> {
        val seeds = source.integerSeeds(stop) {
            native = native.copy(workSpent = saturatedAdd(native.workSpent, 1))
            external.charge(1)
        }.mapIndexed { id, value -> pins.lower[plan.integerCoordinate(id)] ?: value }
        val built = buildNonlinearIntegerLocalSearchModel(source, pins, seeds)
        val recipe = LocalSearchCatalog.leadRecipe(built.model.problem, optimizing = false, preferNonlinear = true)
        val completion = CandidateCompletion { candidate, cancellation ->
            val bools = (0 until source.boolCount).associateWith(candidate::boolValue)
            val lower = mutableMapOf<Int, BigFraction>()
            val upper = mutableMapOf<Int, BigFraction>()
            for (id in 0 until built.sourceIntCount) {
                val value = built.wideIntPins[id] ?: BigFraction.ofLong(candidate.intValue(id))
                lower[id] = value
                upper[id] = value
            }
            val before = neighborhoodQueries
            val checked = checkCondition(ExactNeighborhoodCondition(bools, lower, upper), cancellation, shared)
            val work = (neighborhoodQueries - before).coerceAtLeast(1L)
            when (checked) {
                is ExactNeighborhoodResult.Witness -> {
                    val witness = checked.sample
                    val reals = DoubleArray(built.sourceRealCount) { witness.approximateRealValue(it) }
                    val projected = candidate.copy(reals = reals).also { it.completedSourceWitness = witness }
                    Completion.Witness(projected, work)
                }
                ExactNeighborhoodResult.Refuted -> Completion.Refuted(work = work)
                ExactNeighborhoodResult.Undecided, ExactNeighborhoodResult.Paused -> Completion.Undecided(work = work)
            }
        }
        val lsEngine = LocalSearchEngine(
            built.model,
            strategy = recipe.strategy,
            optimizeStrategy = recipe.optimizeStrategy,
            seedImplicitOnRestart = recipe.seedImplicitOnRestart,
            completion = completion,
            tuning = tuning.localSearch,
        )
        val base = polynomial.strategy.localSearch
        val finiteAssumptions = Assumptions(
            polynomial.strategy.assumptions.bools,
            polynomial.strategy.assumptions.ints.filterKeys { it !in built.wideIntPins },
        )
        val effectiveStop = base.cancellation or stop
        val lsParams = base.copy(
            randomSeed = seed,
            maxFlips = maximumMoves,
            maxInstructions = maximumInstructions,
            assumptions = finiteAssumptions,
            initialAssignment = built.initialAssignment,
            cancellation = effectiveStop,
            nodeBudget = nodeBudget,
        ).withLifetimeCancellation(effectiveStop)
        return lsEngine to lsParams
    }

    private fun openNeighborhood(
        shared: NonlinearIntegerSharedState,
        seed: Long,
        maximumMoves: Long,
        maximumInstructions: Long = Long.MAX_VALUE,
    ): ExactNeighborhood {
        val centers = source.integerSeeds(stop) {
            native = native.copy(workSpent = saturatedAdd(native.workSpent, 1))
            external.charge(1)
        }.mapIndexed { id, value -> pins.lower[plan.integerCoordinate(id)] ?: value }
        return ExactNeighborhood(
            source.boolCount, centers,
            { condition, cancellation -> checkCondition(condition, cancellation, shared) },
            coordinateValues = { sample ->
                List(sample.numIntVars) { BigFraction.ofInteger(sample.exactIntValue(it)) }
            },
            seed = seed, nodeBudget = nodeBudget?.allowance,
            maximumMoves = maximumMoves, maximumInstructions = maximumInstructions,
            nativeWork = { neighborhoodQueries },
        )
    }

    private fun openBnbSearch(): NonlinearIntegerBnbSearch = NonlinearIntegerBnbSearch(
        source = source,
        pins = pins,
        polynomial = polynomial,
        maxNodes = minOf(params.maximumCandidates, polynomial.strategy.backtrack.decisionLimit),
        external = external,
        nodeAllowance = nodeBudget?.allowance,
        scope = scope,
        buildSample = ::sample,
        onProgress = { stats, declined, progress ->
            native = stats
            if (declined != null && resource == null) resource = declined
            searchStats = progress
        },
        tuning = tuning,
    )

    override fun check(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): ExactNeighborhoodResult =
        checkCondition(condition, cancellation, sharedState = null)

    private fun checkCondition(
        condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl,
        sharedState: NonlinearIntegerSharedState?,
    ): ExactNeighborhoodResult {
        require(condition.cutoff == null) { "nonlinear integer satisfaction has no objective cutoff" }
        fun remap(values: Map<Int, BigFraction>): Map<Int, BigFraction> = values.mapKeys { (id, _) ->
            require(id in source.integerCoordinates.indices) { "nonlinear neighborhood coordinate out of range" }
            plan.integerCoordinate(id)
        }
        if (condition.bools.any { (id, value) -> pins.bools[id]?.let { it != value } == true }) {
            return ExactNeighborhoodResult.Refuted
        }
        val constrained = PolynomialCondition(
            condition.bools + pins.bools,
            tightestBounds(remap(condition.lower), pins.lower, true),
            tightestBounds(remap(condition.upper), pins.upper, false),
        )
        val checked = query(
            constrained,
            minOf(params.maximumCandidates, NONLINEAR_NEIGHBORHOOD_CANDIDATES),
            cancellation,
            sharedState,
        )
        return when (val result = checked) {
            is QfNraResult.Satisfiable -> ExactNeighborhoodResult.Witness(sample(result.assignment))
            is QfNraResult.Unsatisfiable -> ExactNeighborhoodResult.Refuted
            is QfNraResult.Unknown -> ExactNeighborhoodResult.Undecided
        }
    }

    private fun query(
        condition: PolynomialCondition,
        cap: Long,
        cancellation: ExecutionControl = ExecutionControl.Never,
        sharedState: NonlinearIntegerSharedState? = null,
    ): QfNraResult {
        val remaining = polynomial.maximumWork?.let { (it - native.workSpent).coerceAtLeast(0) }
        val execution = solveNonlinearIntegers(
            source,
            NonlinearIntegerParams(
                arithmetic = QfNraParams(
                    stop or cancellation, remaining,
                    polynomial.polynomialLimits,
                    bnbTuning = tuning.bnb,
                    lpEngineTuning = tuning.lpEngine,
                ),
                maximumCandidates = cap,
            ),
            condition,
            sharedState = sharedState,
        )
        native = native.followedBy(execution.stats.polynomial)
        neighborhoodQueries = saturatedAdd(neighborhoodQueries, execution.stats.checks)
        resource = (execution.result as? QfNraResult.Unknown)?.resource?.theoryResource ?: resource
        return execution.result
    }

    private fun sample(assignment: QfNraAssignment, exactInts: List<BigInt>? = null): Sample {
        val integers = exactInts ?: (0 until plan.sourceIntCount).map {
            requireNotNull(assignment.realValue(plan.integerCoordinate(it)).rational).num
        }
        val reals = (0 until plan.sourceRealCount).map { assignment.realValue(plan.realCoordinate(it)) }
        return algebraicSample(assignment.bools, integers, reals).also { sample ->
            val publication = CompletedEnginePublication.Witness(binding, sample, null)
            sample.witnessCertificate = EvidenceCertificate.published(publication)
        }
    }

    private fun capture(sample: Sample): OpenTheoryAssignment = nonlinearIntegerAssignment(sample)
    private fun incompleteReason(): TerminationReason = when {
        polynomial.timeout() -> TerminationReason.Timeout
        polynomial.cancellation() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }
}

internal fun algebraicSample(bools: BooleanArray, integers: List<BigInt>, reals: List<AlgebraicReal>): Sample = Sample(
    bools,
    if (integers.all { it.fitsLong() }) LongArray(integers.size) { integers[it].toLongExact() } else longArrayOf(),
    DoubleArray(reals.size) { reals[it].guideDouble },
    exactInts = integers,
    algebraicReals = reals,
)

internal fun nonlinearIntegerAssignment(sample: Sample): OpenTheoryAssignment = OpenTheoryAssignment.Rebuilt(
    OpenTheoryAssignment.ExactNra(ExactNraAssignment(sample.bools, requireNotNull(sample.algebraicReals))),
    sample.bools,
    Array(sample.numIntVars) { sample.exactIntValue(it) },
)
