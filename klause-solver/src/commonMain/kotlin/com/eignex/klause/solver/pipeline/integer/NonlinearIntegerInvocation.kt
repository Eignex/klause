package com.eignex.klause.solver.pipeline.integer
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodRepair
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.meta.alns.tightestBounds
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchArm
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.StrategyArmSpec
import com.eignex.klause.portfolio.family
import com.eignex.klause.portfolio.neighborhoodAlnsWorker
import com.eignex.klause.portfolio.strategyRoutePortfolio
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.execution.PinnedSearchCompletion
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.execution.sourceArmFactories
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.ExactNraAssignment
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.withStats
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.SymbolicSatisfaction
import com.eignex.klause.solver.pipeline.polynomial.buildNonlinearIntegerLocalSearchModel
import com.eignex.klause.solver.pipeline.polynomial.forSlot
import com.eignex.klause.solver.pipeline.polynomial.runToEnd
import com.eignex.klause.solver.pipeline.polynomial.searchEngine
import com.eignex.klause.solver.pipeline.polynomial.searchParams
import com.eignex.klause.solver.pipeline.polynomial.sourceCompletion
import com.eignex.klause.solver.pipeline.polynomial.theoryResource
import com.eignex.klause.solver.pipeline.polynomial.withinInstructions
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedFactorQuadratic
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.numericalProjection
import com.eignex.klause.solver.source.satisfactionArithmetic
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.theory.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.theory.PolynomialTheoryExecution
import com.eignex.klause.solver.theory.PolynomialTheoryResource
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.solver.theory.stopReason
import com.eignex.klause.solver.theory.withSourceSemantics
import com.eignex.klause.source.ExecutionStrategy
import com.eignex.klause.source.SourcePointCompletion
import com.eignex.klause.source.SourceSolveArm
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnia.NonlinearIntegerParams
import com.eignex.klause.theory.qfnia.NonlinearIntegerSharedState
import com.eignex.klause.theory.qfnia.integerSeeds
import com.eignex.klause.theory.qfnia.solveNonlinearIntegers
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.theory.qfnra.followedBy
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.numeric.guideDouble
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
    sourceArms: List<SourceSolveArm> = emptyList(),
): PolynomialTheoryExecution {
    require(cores > 0)
    val projection = (request.preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection
    if (arithmetic == SourceArithmetic.NUMERICAL) {
        val numerical = request.numericalProjection
        val result = when {
            numerical == null -> PolynomialTheoryExecution(
                OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY), PolynomialTheoryStats(),
            )
            engine.pureLocalSearch -> NumericalIntegerLocalSearch(numerical, params, tuning).satisfy()
            else -> executeNumericalNonlinearInteger(numerical, params, tuning)
        }
        return result.withSourceSemantics(request.preparedPlan.sourceSemantics)
    }
    // The finite traversal runs whole and outside a portfolio, so it has no seat for the arms of the source.
    if (projection?.finiteOwnership != null) {
        return executeFiniteNonlinearInteger(request, projection, params, engine, tuning)
            .withSourceSemantics(request.preparedPlan.sourceSemantics)
    }
    fun run(scope: ExecutionScope?): PolynomialTheoryExecution =
        if (engine == FiniteEngine.MIXED || (engine.isWitnessOnly && cores > 1) || sourceArms.isNotEmpty()) {
            executeNonlinearIntegerPortfolio(request, params, cores, engine, tuning, sourceArms, scope)
        } else {
            NonlinearIntegerInvocation(request, params, engine, tuning = tuning, scope = scope).execute()
        }

    val execution = if (cores > 1 && !engine.isWitnessOnly) executionScope(cores, ::run) else run(null)
    return execution.withSourceSemantics(request.preparedPlan.sourceSemantics)
}

@Suppress("LongParameterList")
private fun executeNonlinearIntegerPortfolio(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    cores: Int,
    engine: FiniteEngine,
    tuning: EngineTuning,
    sourceArms: List<SourceSolveArm>,
    execution: ExecutionScope?,
): PolynomialTheoryExecution {
    val plan = request.preparedPlan
    if (!plan.capabilities.admission(engine).runnable) return PolynomialTheoryExecution(
        OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY), PolynomialTheoryStats(),
    )
    val polynomial = params.polynomial
    val lifetime = if (execution == null) polynomial else polynomial.copy(
        cancellation = polynomial.cancellation or ExecutionControl { execution.isCancelled },
    )
    val scope = QuadraticNativeScope(lifetime, concurrent = cores > 1)
    val binding = EngineInvocation(
        plan, ModelIdentity.of(request.problem), sourceAssumptions = polynomial.strategy.assumptions,
    )
    val workers = ArrayList<NonlinearIntegerInvocation>()
    fun quota(slot: PortfolioWorkerSlot) = scope.worker(slot.index, polynomial.maximumWork?.let(slot::nativeAllowance))
    fun opened(slot: PortfolioWorkerSlot, armEngine: FiniteEngine, lanes: ExecutionScope?): NonlinearIntegerInvocation {
        val native = quota(slot)
        return NonlinearIntegerInvocation(request, params.forWorker(slot, native), armEngine, binding, tuning, lanes)
            .also { worker -> slot.own(AutoCloseable { native.observe(worker.nativeStats) }) }
    }
    val result = binding.strategyRoutePortfolio(
        plan.capabilities.admission(engine).portfolioArms(engine),
        cores,
        "exact-nia",
        LocalSearchCatalog.nonlinearArms(Kind.CSP),
        controls = { total ->
            PortfolioInvocationControls(
                // The complete arm splits its own frontier. Extra seats would repeat its root.
                parallelism = if (execution == null) cores else minOf(cores, total),
                executionScope = execution,
                seed = polynomial.strategy.portfolioSeed(engine) ?: 1L,
                cancellation = scope.polynomial,
                nodeBudget = params.nodeBudget ?: polynomial.strategy.nodeBudget(engine),
                reseedStaleThreshold = 0,
            )
        },
        extraFactories = { first ->
            sourceArmFactories(sourceArms, first, binding, params = { slot ->
                val decisionCap = minOf(params.maximumCandidates, polynomial.strategy.backtrack.decisionLimit)
                TheoryParams(
                    maxDecisions = slot.nativeAllowance(decisionCap),
                    nodeBudget = slot.nodeBudget, randomSeed = slot.seed,
                    cancellation = quota(slot).polynomial or slot.cancellation,
                )
            }) { slot, _ -> opened(slot, FiniteEngine.BACKTRACK, lanes = null).pointCompletion() }
        },
    ) { spec ->
        spec.factory(binding) { slot ->
            opened(slot, spec.strategy.engine, execution).also { workers += it }.worker(spec, slot)
        }
    }.use { it.solve(scope.polynomial) }
    val published = result.openResult(::nonlinearIntegerAssignment) { reason -> polynomial.stopReason { reason } }
    return PolynomialTheoryExecution(published, scope.polynomialStats, workers.firstNotNullOfOrNull { it.resource })
}

internal fun NonlinearIntegerTheoryParams.forWorker(
    slot: PortfolioWorkerSlot,
    scope: QuadraticNativeScope,
): NonlinearIntegerTheoryParams = copy(
    polynomial = polynomial.copy(cancellation = scope.polynomial, maximumWork = null,
        strategy = polynomial.strategy.forSlot(slot)),
    maximumCandidates = slot.nativeAllowance(maximumCandidates),
    maximumMoves = slot.heuristicAllowance(maximumMoves),
    nodeBudget = slot.nodeBudget,
)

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
    NumericalIntegerLocalSearch(projection, params, tuning, factorQuadratic)
        .optimize(objective, maximize, onAccepted)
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
) : NeighborhoodRepair {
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
    private var guideWork = 0L
    private val spent: Long get() = saturatedAdd(native.workSpent, guideWork)
    val nativeStats: QfNraStats get() = native.copy(workSpent = spent)
    private val external = polynomial.timeout.withAccounting(polynomial.cancellation) or polynomial.cancellation
    private val stop = external or ExecutionControl {
        polynomial.maximumWork?.let { spent >= it } == true || resource != null ||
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
                val solved = localSearchOver(shared, seed, maximumMoves = cap).solve()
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
                spent,
                native.dyadicAttempts,
                native.dyadicBases,
                native.coupledWorkDeclines,
                native.dyadicPreExtractionDeclines,
            ),
            resource,
        )
    }

    fun worker(spec: StrategyArmSpec, slot: PortfolioWorkerSlot): PortfolioWorker {
        val (strategy, armId, label, lsArm) = spec
        val identity = ModelIdentity.of(source)
        if (strategy == ExecutionStrategy.COMPLETE) {
            return PortfolioWorker.ofSolve(
                label,
                armId,
                resumable = { openBnbSearch() },
            ) { _, _ -> error("nonlinear traversal runs by slice") }
                .bindEvidence(identity)
        }
        val shared = slot.own(NonlinearIntegerSharedState())
        if (strategy == ExecutionStrategy.LOCAL_SEARCH) {
            val maxFlips = minOf(params.maximumMoves, polynomial.strategy.localSearch.maxFlips)
            return PortfolioWorker.ofSolve(
                label,
                armId,
                countsInstructions = true,
                resumable = { localSearchOver(shared, slot.seed, maxFlips, lsArm = lsArm).open() },
            ) { global, budget ->
                localSearchOver(shared, slot.seed, maxFlips, budget, lsArm).open()
                    .runToEnd(global, stop, ::incompleteReason)
            }.also { it.family = ArmFamily.LocalSearch }.bindEvidence(identity, provesResults = false)
        }
        return neighborhoodAlnsWorker(
            label,
            armId,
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

    private fun localSearchOver(
        shared: NonlinearIntegerSharedState,
        seed: Long,
        maximumMoves: Long,
        instructions: Long? = null,
        lsArm: LocalSearchArm? = null,
    ): SymbolicSatisfaction {
        val meter = if (polynomial.maximumWork == null && external.accounting == null) null else WorkMeter { units ->
            guideWork = saturatedAdd(guideWork, units)
            external.charge(units)
        }
        val base = polynomial.strategy.localSearch
        val lifetime = base.cancellation or stop
        val built = buildNonlinearIntegerLocalSearchModel(
            source, pins, integerCenters(lifetime), guideStop = lifetime, guideWork = meter,
        )
        val completion = built.sourceCompletion(
            source.boolCount,
            { it },
            { lpWorkToMoves(native.workSpent.toDouble()) },
        ) { condition, slice ->
            checkCondition(condition, slice, shared)
        }
        return SymbolicSatisfaction(
            built.searchEngine(completion, tuning.localSearch, arm = lsArm),
            built.searchParams(
                base.copy(randomSeed = seed, maxFlips = maximumMoves).withinInstructions(instructions),
                polynomial.strategy.assumptions, lifetime, nodeBudget,
            ),
            stopReason = { if (stop()) incompleteReason() else null },
        )
    }

    private fun integerCenters(control: ExecutionControl = stop): List<BigFraction> = source.integerSeeds(control) {
        native = native.copy(workSpent = saturatedAdd(native.workSpent, 1))
        external.charge(1)
    }.mapIndexed { id, value -> pins.lower[plan.integerCoordinate(id)] ?: value }

    private fun openNeighborhood(
        shared: NonlinearIntegerSharedState,
        seed: Long,
        maximumMoves: Long,
        maximumInstructions: Long = Long.MAX_VALUE,
    ): NeighborhoodAlns = NeighborhoodAlns(
        source.boolCount, integerCenters(),
        { condition, cancellation -> checkCondition(condition, cancellation, shared) },
        coordinateValues = { sample ->
            List(sample.numIntVars) { BigFraction.ofInteger(sample.exactIntValue(it)) }
        },
        seed = seed, nodeBudget = nodeBudget?.allowance,
        maximumMoves = maximumMoves, maximumInstructions = maximumInstructions,
        nativeWork = { neighborhoodQueries },
    )

    // Completes the point of a source arm by branching over the columns it leaves open.
    fun pointCompletion(): SourcePointCompletion = PinnedSearchCompletion(external) { point, slice ->
        val fixed = HashMap<Int, BigFraction>(point.ints.size + point.reals.size)
        for ((id, value) in point.ints) fixed[plan.integerCoordinate(id)] = BigFraction.ofInteger(value)
        for ((id, value) in point.reals) fixed[plan.realCoordinate(id)] = value
        val held = PolynomialCondition(point.bools, fixed, fixed)
        if (held.isEmpty) null else openBnbSearch(held, slice)
    }

    private fun openBnbSearch(
        pins: PolynomialCondition = this.pins,
        containingSlice: ExecutionControl = ExecutionControl.Never,
    ): NonlinearIntegerBnbSearch = NonlinearIntegerBnbSearch(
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
        containingSlice = containingSlice,
    )

    override fun check(condition: NeighborhoodCondition, cancellation: ExecutionControl): NeighborhoodResult =
        checkCondition(condition, cancellation, sharedState = null)

    private fun checkCondition(
        condition: NeighborhoodCondition,
        cancellation: ExecutionControl,
        sharedState: NonlinearIntegerSharedState?,
    ): NeighborhoodResult {
        require(condition.cutoff == null) { "nonlinear integer satisfaction has no objective cutoff" }
        fun remap(values: Map<Int, BigFraction>): Map<Int, BigFraction> = values.mapKeys { (id, _) ->
            require(id in source.integerCoordinates.indices) { "nonlinear neighborhood coordinate out of range" }
            plan.integerCoordinate(id)
        }
        if (condition.bools.any { (id, value) -> pins.bools[id]?.let { it != value } == true }) {
            return NeighborhoodResult.Refuted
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
            is QfNraResult.Satisfiable -> NeighborhoodResult.Witness(sample(result.assignment))
            is QfNraResult.Unsatisfiable -> NeighborhoodResult.Refuted
            is QfNraResult.Unknown -> NeighborhoodResult.Undecided
        }
    }

    private fun query(
        condition: PolynomialCondition,
        cap: Long,
        cancellation: ExecutionControl = ExecutionControl.Never,
        sharedState: NonlinearIntegerSharedState? = null,
    ): QfNraResult {
        val remaining = polynomial.maximumWork?.let { (it - spent).coerceAtLeast(0) }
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

@InternalKlauseApi
fun algebraicSample(bools: BooleanArray, integers: List<BigInt>, reals: List<AlgebraicReal>): Sample = Sample(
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
