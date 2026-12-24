package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.family
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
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
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.numericalFlatZinc
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnia.NonlinearIntegerParams
import com.eignex.klause.theory.qfnia.NonlinearIntegerStrategy
import com.eignex.klause.theory.qfnia.integerSeeds
import com.eignex.klause.theory.qfnia.solveNonlinearIntegers
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.toLongExact
import kotlin.time.TimeSource

/**
 * Execute the original nonlinear source across integer search and exact heuristic neighborhoods.
 * Heuristic failures and incomplete integer candidate exhaustion never refute the whole source.
 */
fun OpenTheoryPipeline.execute(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams = NonlinearIntegerTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): PolynomialTheoryExecution = execute(request, params, engine, 1)

/** Execute a native nonlinear source using the requested lane count; FIXED retains one worker. */
fun OpenTheoryPipeline.execute(
    request: NonlinearIntegerTheoryRequest,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution {
    require(cores > 0)
    val projection = (request.preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection
    val semantics = request.preparedPlan.sourceSemantics
    if (semantics?.relaxesFeasibility == true) {
        val numerical = request.numericalProjection
        val result = if (numerical != null && !engine.pureLocalSearch) {
            executeNumericalNonlinearInteger(numerical, params)
        } else {
            PolynomialTheoryExecution(OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY),
                PolynomialTheoryStats())
        }
        return result.withSourceSemantics(semantics)
    }
    if (projection?.finiteOwnership != null) {
        return executeFiniteNonlinearInteger(request, projection, params, engine)
            .withSourceSemantics(request.preparedPlan.sourceSemantics)
    }
    return (
        if (engine == FiniteEngine.MIXED || (engine != FiniteEngine.FIXED && cores > 1)) {
            NonlinearIntegerPortfolio(request, params, cores, engine).execute()
        } else {
            NonlinearIntegerInvocation(request, params, engine).execute()
        }
        )
        .withSourceSemantics(request.preparedPlan.sourceSemantics)
}

/** Projection searched over floating-point boxes, or null when the source keeps exact semantics. */
internal val NonlinearIntegerTheoryRequest.numericalProjection: FactorPolynomialProjection?
    get() = (preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection?.takeIf {
        it.original.numericalFlatZinc
    }

internal fun NonlinearIntegerTheoryRequest.optimizeNumerically(
    projection: FactorPolynomialProjection,
    objective: LinearObjective,
    maximize: Boolean,
    params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
): OpenTheoryExecution = if (engine.pureLocalSearch) {
    incompleteOpenExecution(objective, TerminationReason.Unsupported)
        .withSourceSemantics(preparedPlan.sourceSemantics)
} else {
    optimizeNumericalNonlinearInteger(projection, params, objective, maximize, onAccepted)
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
) : ExactNeighborhoodCompletion {
    private val source = request.problem
    private val plan = request.preparedPlan
    private val polynomial = params.polynomial
    private val nodeBudget = params.nodeBudget ?: polynomial.strategy.backtrack.nodeBudget
        ?: polynomial.strategy.localSearch.nodeBudget
    private val started = TimeSource.Monotonic.markNow()
    private var native = QfNraStats(0, 0, 0)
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
        val moves = minOf(
            params.maximumMoves,
            polynomial.strategy.localSearch.maxFlips,
            polynomial.strategy.localSearch.maxInstructions ?: Long.MAX_VALUE,
        )
        val reason = { incompleteReason() }
        var result: OpenTheoryResult? = null
        var heuristicStats = SolveStats.EMPTY
        fun search() {
            val solved = openBnbSearch().use { bnb ->
                requireNotNull(bnb.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
            }
            result = when (solved) {
                is SolveResult.Sat -> OpenTheoryResult.Sat(capture(solved.assignment), solved.stats)
                is SolveResult.Unsat -> OpenTheoryResult.Unsat(solved.stats)
                is SolveResult.Unknown -> OpenTheoryResult.Unknown(solved.reason, solved.stats)
            }
        }
        fun walk(adaptive: Boolean, cap: Long) {
            if (result != null || stop()) return
            val centers = source.integerSeeds(stop) {
                native = native.copy(workSpent = saturatedAdd(native.workSpent, 1))
                external.charge(1)
            }.mapIndexed { id, value ->
                pins.lower[source.integerCoordinates[id]] ?: value
            }
            val neighborhood = ExactNeighborhood(
                source.boolCount, centers, this,
                coordinateValues = { sample ->
                    List(sample.numIntVars) { BigFraction.of(sample.exactIntValue(it), BIG_ONE) }
                },
                adaptive = adaptive, seed = polynomial.strategy.localSearch.randomSeed ?: 1L,
                nodeBudget = nodeBudget?.allowance, maximumMoves = cap, nativeWork = { native.workSpent },
            )
            neighborhood.advance(stop, Long.MAX_VALUE)
            val solved = neighborhood.solveResult(reason())
            heuristicStats = heuristicStats.mergedWith(solved.stats)
            if (solved is SolveResult.Sat) result = OpenTheoryResult.Sat(capture(solved.assignment), solved.stats)
        }
        when (engine) {
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> search()
            FiniteEngine.LOCAL_SEARCH -> walk(false, moves)
            FiniteEngine.ALNS -> walk(true, minOf(moves, polynomial.strategy.alnsIterations.toLong()))
            FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
        }
        val stats = searchStats.mergedWith(heuristicStats).copy(
            run = RunStats(
                "nonlinear-integer-${engine.id}",
                started.elapsedNow().inWholeMilliseconds,
                external(),
            )
        )
        val published = when (val solved = result) {
            is OpenTheoryResult.Sat -> if (external()) {
                OpenTheoryResult.Unknown(incompleteReason(), stats)
            } else {
                solved.copy(stats = stats)
            }
            is OpenTheoryResult.Unsat -> if (external()) {
                OpenTheoryResult.Unknown(incompleteReason(), stats)
            } else {
                solved.copy(stats = stats)
            }
            is OpenTheoryResult.Unknown -> solved.copy(stats = stats)
            null -> OpenTheoryResult.Unknown(incompleteReason(), stats)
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
        val adaptive = strategy == ExecutionStrategy.ALNS
        return exactNeighborhoodWorker(
            "${strategy.labelPrefix}+exact-nia",
            strategy.arm,
            family = strategy.family,
            objective = null,
            lifetime = stop,
            timeout = polynomial.timeout,
            exhausted = { stop() },
            open = {
                val centers = source.integerSeeds(stop) {
                    native = native.copy(workSpent = saturatedAdd(native.workSpent, 1))
                    external.charge(1)
                }.mapIndexed { id, value -> pins.lower[plan.integerCoordinate(id)] ?: value }
                ExactNeighborhood(
                    source.boolCount, centers, this,
                    coordinateValues = { sample ->
                        List(sample.numIntVars) { BigFraction.of(sample.exactIntValue(it), BIG_ONE) }
                    }, adaptive = adaptive, seed = slot.seed, nodeBudget = nodeBudget?.allowance,
                    maximumMoves = minOf(
                        params.maximumMoves,
                        polynomial.strategy.localSearch.maxFlips,
                        if (adaptive) polynomial.strategy.alnsIterations.toLong() else Long.MAX_VALUE,
                    ),
                    maximumInstructions = polynomial.strategy.localSearch.maxInstructions ?: Long.MAX_VALUE,
                    nativeWork = { native.workSpent },
                )
            },
        ).bindEvidence(identity, provesResults = false)
    }

    private fun openBnbSearch(): NonlinearIntegerBnbSearch = NonlinearIntegerBnbSearch(
        source = source,
        pins = pins,
        polynomial = polynomial,
        maxNodes = minOf(
            params.maximumCandidates,
            polynomial.strategy.backtrack.maxDecisions,
            polynomial.strategy.backtrack.maxInstructions ?: Long.MAX_VALUE,
        ),
        external = external,
        nodeAllowance = nodeBudget?.allowance,
        buildSample = ::sample,
        onProgress = { stats, declined, progress ->
            native = stats
            if (declined != null && resource == null) resource = declined
            searchStats = progress
        },
    )

    override fun check(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): ExactNeighborhoodResult {
        require(condition.cutoff == null) { "nonlinear integer satisfaction has no objective cutoff" }
        fun remap(values: Map<Int, BigFraction>): Map<Int, BigFraction> = values.mapKeys { (id, _) ->
            require(id in source.integerCoordinates.indices) { "nonlinear neighborhood coordinate out of range" }
            plan.integerCoordinate(id)
        }
        fun intersect(
            bounds: Map<Int, BigFraction>,
            fixed: Map<Int, BigFraction>,
            lower: Boolean,
        ): Map<Int, BigFraction> {
            val result = bounds.toMutableMap()
            for ((id, value) in fixed) {
                val old = result[id]
                result[id] = if (old == null || if (lower) value > old else value < old) value else old
            }
            return result
        }
        if (condition.bools.any { (id, value) -> pins.bools[id]?.let { it != value } == true }) {
            return ExactNeighborhoodResult.Refuted
        }
        val constrained = PolynomialCondition(
            condition.bools + pins.bools,
            intersect(remap(condition.lower), pins.lower, true),
            intersect(remap(condition.upper), pins.upper, false),
        )
        val checked =
            query(constrained, minOf(params.maximumCandidates, NONLINEAR_NEIGHBORHOOD_CANDIDATES), cancellation)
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
    ): QfNraResult {
        val remaining = polynomial.maximumWork?.let { (it - native.workSpent).coerceAtLeast(0) }
        val execution = solveNonlinearIntegers(
            source,
            NonlinearIntegerParams(
                arithmetic = QfNraParams(
                    stop or cancellation, remaining,
                    PolynomialLimits(polynomial.maximumDenseCoefficients, polynomial.maximumMatrixCells),
                ),
                maximumCandidates = cap,
                strategy = if (source.integerCoordinates.count {
                        condition.lower[it] == null || condition.lower[it] != condition.upper[it]
                    } > 1
                ) {
                    NonlinearIntegerStrategy.LOCAL_SEARCH
                } else {
                    NonlinearIntegerStrategy.SEARCH
                },
                seed = polynomial.strategy.backtrack.randomSeed ?: 1L,
            ),
            condition,
        )
        val observed = execution.stats.polynomial
        native = QfNraStats(
            saturatedAdd(native.projectedPolynomials, observed.projectedPolynomials),
            saturatedAdd(native.liftedCells, observed.liftedCells),
            saturatedAdd(native.workSpent, observed.workSpent),
            if (native.dyadicAttempts == null && observed.dyadicAttempts == null) {
                null
            } else {
                saturatedAdd(native.dyadicAttempts ?: 0, observed.dyadicAttempts ?: 0)
            },
            if (native.dyadicBases == null && observed.dyadicBases == null) {
                null
            } else {
                saturatedAdd(native.dyadicBases ?: 0, observed.dyadicBases ?: 0)
            },
            if (native.coupledWorkDeclines == null && observed.coupledWorkDeclines == null) {
                null
            } else {
                saturatedAdd(native.coupledWorkDeclines ?: 0, observed.coupledWorkDeclines ?: 0)
            },
            if (native.dyadicPreExtractionDeclines == null && observed.dyadicPreExtractionDeclines == null) {
                null
            } else {
                saturatedAdd(native.dyadicPreExtractionDeclines ?: 0, observed.dyadicPreExtractionDeclines ?: 0)
            },
        )
        val declined = execution.result as? QfNraResult.Unknown
        resource = declined?.resource?.let {
            when (it) {
                com.eignex.klause.arithmetic.polynomial.PolynomialResource.DENSE_COEFFICIENTS ->
                    PolynomialTheoryResource.DenseCoefficients

                com.eignex.klause.arithmetic.polynomial.PolynomialResource.MATRIX_CELLS ->
                    PolynomialTheoryResource.MatrixCells

                com.eignex.klause.arithmetic.polynomial.PolynomialResource.DEGREE_OVERFLOW ->
                    PolynomialTheoryResource.DegreeOverflow
            }
        } ?: resource
        return execution.result
    }

    private fun sample(assignment: QfNraAssignment, exactInts: List<BigInt>? = null): Sample {
        val integers = exactInts ?: (0 until plan.sourceIntCount).map {
            requireNotNull(assignment.realValue(plan.integerCoordinate(it)).rational).num
        }
        val reals = (0 until plan.sourceRealCount).map { assignment.realValue(plan.realCoordinate(it)) }
        return Sample(
            assignment.bools,
            if (integers.all { it.fitsLong() }) {
                LongArray(integers.size) { integers[it].toLongExact() }
            } else {
                longArrayOf()
            },
            DoubleArray(reals.size) { reals[it].guideDouble },
            exactInts = integers,
            algebraicReals = reals,
        ).also { sample ->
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

internal fun nonlinearIntegerAssignment(sample: Sample): OpenTheoryAssignment = OpenTheoryAssignment.Rebuilt(
    OpenTheoryAssignment.ExactNra(ExactNraAssignment(sample.bools, requireNotNull(sample.algebraicReals))),
    sample.bools,
    Array(sample.numIntVars) { sample.exactIntValue(it) },
)
