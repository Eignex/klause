package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.solver.ResumableSolve
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.result.RunStats
import com.eignex.klause.solver.result.SearchStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.theory.qfnia.NonlinearIntegerCellStats
import com.eignex.klause.theory.qfnia.NonlinearIntegerCursor
import com.eignex.klause.theory.qfnia.NonlinearIntegerParams
import com.eignex.klause.theory.qfnia.NonlinearIntegerResidueCounts
import com.eignex.klause.theory.qfnia.NonlinearIntegerRootCounts
import com.eignex.klause.theory.qfnia.NonlinearIntegerRootStore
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
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.toLongExact
import kotlin.time.TimeSource

/** A source-preserving nonlinear integer satisfaction request, including mixed real constraints. */
class NonlinearIntegerTheoryRequest internal constructor(
    /** Original declarations and exact polynomial source formula. */
    val problem: NonlinearIntegerProblem,
    /** Shared immutable source ownership and exact declaration-to-numeric mapping. */
    val preparedPlan: PreparedSourcePlan,
) {
    internal constructor(problem: NonlinearIntegerProblem) : this(problem, problem.prepareExecutionPlan())
}

/** Select sound incomplete integer search with exact continuous completion. */
fun NonlinearIntegerProblem.pipelineRequest(): NonlinearIntegerTheoryRequest = NonlinearIntegerTheoryRequest(this)

/** Invocation controls for integer candidate search and exact source neighborhoods. */
data class NonlinearIntegerTheoryParams(
    /** Polynomial resource controls and call-scoped source assumptions. */
    val polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
    /** Whole-source integer candidate attempt cap; zero prevents search entry. */
    val maximumCandidates: Long = 1024,
    /** Heuristic neighborhood move cap; zero prevents heuristic entry. */
    val maximumMoves: Long = 256,
    /** Containing decision/move allowance, shared across every strategy. */
    val nodeBudget: NodeBudget? = null,
    /** Enable bounded checked univariate cell production in polynomial completions. */
    val cellRefinement: Boolean = false,
    /** Filter fixed integer tuples using checked mandatory cells of the original source. */
    val reuseSourceCells: Boolean = false,
    /** Alternate ordinary traversal with nearest cell-complement tuples, retaining visited fallback. */
    val steerSourceCells: Boolean = false,
    /** Admit complete integer root sets of mandatory unary polynomial equalities on original integers. */
    val admitIntegerRoots: Boolean = false,
    /** Enable bounded integer residue refutations and Boolean consumption of impossible equality atoms. */
    val residueRefutation: Boolean = false,
) {
    init {
        require(maximumCandidates >= 0 && maximumMoves >= 0)
        require(!reuseSourceCells || cellRefinement) { "integer cell reuse requires cell refinement" }
        require(!steerSourceCells || reuseSourceCells) { "integer cell steering requires cell reuse" }
    }
}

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
        val result = if (projection != null && semantics.effective.format == SourceFormat.FLATZINC &&
            !engine.pureLocalSearch
        ) {
            executeNumericalNonlinearInteger(projection, params)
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
    private var completedCells = NonlinearIntegerCellStats()
    private var retainedCells = NonlinearIntegerCellStats()
    private var completedChecks = 0L
    private var retainedChecks = 0L
    internal val cellStats: NonlinearIntegerCellStats get() = completedCells + retainedCells
    internal val completionChecks: Long get() = completedChecks + retainedChecks
    private val roots = NonlinearIntegerRootStore(source)
    private var completedRoots = NonlinearIntegerRootCounts()
    private var retainedRoots = NonlinearIntegerRootCounts()
    internal val rootCounts: NonlinearIntegerRootCounts get() = completedRoots + retainedRoots
    private var completedResidues = NonlinearIntegerResidueCounts()
    private var retainedResidues = NonlinearIntegerResidueCounts()
    internal val residueCounts: NonlinearIntegerResidueCounts
        get() = completedResidues + retainedResidues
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
        val candidates = minOf(
            params.maximumCandidates,
            polynomial.strategy.backtrack.maxDecisions,
            polynomial.strategy.backtrack.maxInstructions ?: Long.MAX_VALUE,
        )
        val moves = minOf(
            params.maximumMoves,
            polynomial.strategy.localSearch.maxFlips,
            polynomial.strategy.localSearch.maxInstructions ?: Long.MAX_VALUE,
        )
        val reason = { incompleteReason() }
        var result: OpenTheoryResult? = null
        var heuristicStats = SolveStats.EMPTY
        fun search(cap: Long, nativeCap: Long? = null) {
            if (result != null || stop()) return
            val allowed = minOf(cap, nodeBudget?.allowance?.decisionsLeft() ?: Long.MAX_VALUE)
            when (val checked = query(pins, allowed, nativeCap = nativeCap)) {
                is QfNraResult.Satisfiable -> result = OpenTheoryResult.Sat(capture(checked.assignment), searchStats)
                is QfNraResult.Unsatisfiable -> result = OpenTheoryResult.Unsat(searchStats)
                is QfNraResult.Unknown -> Unit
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
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> search(candidates)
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
        val published = if (stop()) {
            OpenTheoryResult.Unknown(incompleteReason(), stats)
        } else {
            when (val solved = result) {
                is OpenTheoryResult.Sat -> solved.copy(stats = stats)
                is OpenTheoryResult.Unsat -> solved.copy(stats = stats)
                else -> OpenTheoryResult.Unknown(incompleteReason(), stats)
            }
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
            integerCells = cellReuseStats(params, listOf(this)),
            integerRoots = integerRootStats(params, listOf(this)),
            integerResidues = integerResidueStats(params, listOf(this)),
        )
    }

    fun worker(arm: Int, slot: PortfolioWorkerSlot): PortfolioWorker {
        val identity = ModelIdentity.of(source)
        if (arm == 0) {
            return PortfolioWorker.ofSolve(
                "bt+exact-nia",
                arm,
                resumable = { retainedSearch(slot) },
            ) { _, _ -> error("nonlinear traversal runs by slice") }
                .bindEvidence(identity)
        }
        val adaptive = arm == 2
        return exactNeighborhoodWorker(
            if (adaptive) "alns+exact-nia" else "ls+exact-nia",
            arm,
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

    private fun retainedSearch(slot: PortfolioWorkerSlot): ResumableSolve = object : ResumableSolve {
        private val cursor = NonlinearIntegerCursor(
            source,
            NonlinearIntegerParams(
                arithmetic = QfNraParams(
                    stop, polynomial.maximumWork,
                    PolynomialLimits(polynomial.maximumDenseCoefficients, polynomial.maximumMatrixCells),
                    cellRefinement = params.cellRefinement,
                ),
                maximumCandidates = minOf(
                    params.maximumCandidates,
                    polynomial.strategy.backtrack.maxDecisions,
                    polynomial.strategy.backtrack.maxInstructions ?: Long.MAX_VALUE,
                ),
                strategy = NonlinearIntegerStrategy.SEARCH,
                seed = slot.seed,
                reuseSourceCells = params.reuseSourceCells,
                steerSourceCells = params.steerSourceCells,
                admitIntegerRoots = params.admitIntegerRoots,
                residueRefutation = params.residueRefutation,
            ),
            pins,
            roots,
        )
        private val slice: SliceBudget = SliceBudget({
            saturatedAdd(cursor.stats.candidates, cursor.stats.polynomial.workSpent)
        }, { 0L }, { 0L })
        private var result: SolveResult? = null
        override val isDone: Boolean get() = result != null
        override val stats: SolveStats get() = searchStats
        override val work: Long get() = slice.spent()

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
            result?.let { return it }
            if (!slice.begin(sliceMillis, sliceNodes)) return null
            val segment = global or ExecutionControl { slice.expired() }
            val before = cursor.stats.candidates
            val offered = if (sliceNodes < 0) Long.MAX_VALUE else sliceNodes
            val cap = minOf(offered, nodeBudget?.allowance?.decisionsLeft() ?: Long.MAX_VALUE)
            val checked = cursor.runSlice(segment, cap)
            native = cursor.stats.polynomial
            retainedCells = cursor.stats.cells
            retainedRoots = cursor.stats.roots
            retainedResidues = cursor.stats.residues
            retainedChecks = cursor.stats.checks
            searchStats = searchStats.copy(search = SearchStats(nodes = SumResult(cursor.stats.candidates.toDouble())))
            var charged = cursor.stats.candidates - before
            while (charged > 0) {
                nodeBudget?.allowance?.spend()
                charged--
            }
            (checked?.result as? QfNraResult.Unknown)?.resource?.let { declined ->
                resource = when (declined) {
                    com.eignex.klause.arithmetic.polynomial.PolynomialResource.DENSE_COEFFICIENTS ->
                        PolynomialTheoryResource.DenseCoefficients

                    com.eignex.klause.arithmetic.polynomial.PolynomialResource.MATRIX_CELLS ->
                        PolynomialTheoryResource.MatrixCells

                    com.eignex.klause.arithmetic.polynomial.PolynomialResource.DEGREE_OVERFLOW ->
                        PolynomialTheoryResource.DegreeOverflow
                }
            }
            result = when (val verdict = checked?.result) {
                is QfNraResult.Satisfiable -> SolveResult.Sat(sample(verdict.assignment), stats)
                is QfNraResult.Unsatisfiable -> SolveResult.Unsat(stats = stats)
                is QfNraResult.Unknown -> SolveResult.Unknown(incompleteReason(), stats)
                null -> if (stop() || global()) SolveResult.Unknown(incompleteReason(), stats) else null
            }
            slice.noteOverspend()
            return result
        }

        override fun close() = cursor.close()
    }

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
        val checked = query(constrained, minOf(params.maximumCandidates, 16), cancellation, heuristic = true)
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
        heuristic: Boolean = false,
        nativeCap: Long? = null,
    ): QfNraResult {
        val totalRemaining = polynomial.maximumWork?.let { (it - native.workSpent).coerceAtLeast(0) }
        val remaining = when {
            nativeCap == null -> totalRemaining
            totalRemaining == null -> nativeCap
            else -> minOf(nativeCap, totalRemaining)
        }
        val execution = solveNonlinearIntegers(
            source,
            NonlinearIntegerParams(
                arithmetic = QfNraParams(
                    stop or cancellation, remaining,
                    PolynomialLimits(polynomial.maximumDenseCoefficients, polynomial.maximumMatrixCells),
                    cellRefinement = params.cellRefinement,
                ),
                maximumCandidates = cap,
                strategy = if (heuristic && source.integerCoordinates.count {
                        condition.lower[it] == null || condition.lower[it] != condition.upper[it]
                    } > 1
                ) {
                    NonlinearIntegerStrategy.LOCAL_SEARCH
                } else {
                    NonlinearIntegerStrategy.SEARCH
                },
                seed = polynomial.strategy.backtrack.randomSeed ?: 1L,
                reuseSourceCells = params.reuseSourceCells,
                steerSourceCells = params.steerSourceCells,
                admitIntegerRoots = params.admitIntegerRoots,
                residueRefutation = params.residueRefutation,
            ),
            condition,
            roots,
        )
        val observed = execution.stats.polynomial
        completedCells += execution.stats.cells
        completedRoots += execution.stats.roots
        completedResidues += execution.stats.residues
        completedChecks += execution.stats.checks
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
        if (!heuristic) {
            searchStats = searchStats.copy(
                search = SearchStats(
                    nodes = SumResult(
                        searchStats.search.nodes.sum + execution.stats.candidates,
                    )
                )
            )
            if (nodeBudget != null) {
                var decisions = execution.stats.candidates
                while (decisions > 0) {
                    nodeBudget.allowance.spend()
                    decisions--
                }
            }
        }
        return execution.result
    }

    private fun sample(assignment: QfNraAssignment): Sample {
        val integers = (0 until plan.sourceIntCount).map {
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

    private fun capture(assignment: QfNraAssignment): OpenTheoryAssignment = capture(sample(assignment))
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
