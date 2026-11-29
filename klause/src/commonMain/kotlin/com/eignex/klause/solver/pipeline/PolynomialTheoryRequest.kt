package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.theory.qfnra.ExactNraAssignment
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf

/** A polynomial request composing exact continuous constraints with finite factors. */
class PolynomialTheoryRequest internal constructor(
    /** Original source identities and polynomial formula. */
    val problem: PolynomialRealProblem,
    /** Shared source ownership and exact completion used by every strategy. */
    val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
    internal val sourcePreparation: PreparedSource? = null,
    internal val originalPlan: PreparedSourcePlan = preparedPlan,
    internal val gapTolerance: OptimalityTolerance? = preparedPlan.sourceSemantics?.effective?.optimalityTolerance,
) {
    internal val sharedModel: SharedPolynomialModel?
        get() = preparedPlan.execution.polynomial?.completion
            .takeIf {
                preparedPlan.originalSource is Problem ||
                    preparedPlan.originalSource is com.eignex.klause.ir.LinearSourceProblem
            }
}

/** Select the complete polynomial-real theory without materializing finite domains. */
fun PolynomialRealProblem.pipelineRequest(): PolynomialTheoryRequest = PolynomialTheoryRequest(this)

/**
 * Select exact polynomial completion for this shared model.
 * Integer columns require finite source domains; every continuous factor must have an exact encoding.
 */
fun Problem.pipelineRequest(): PolynomialTheoryRequest {
    val plan = preparePolynomialExecutionPlan()
    require(plan.execution is PreparedExecution.Polynomial) {
        "the shared polynomial pipeline requires finite integers and exactly encodable continuous factors"
    }
    return plan.polynomialRequest()
}

internal fun PreparedSourcePlan.polynomialRequest(): PolynomialTheoryRequest {
    val shared = requireNotNull(execution.polynomial).completion
    return PolynomialTheoryRequest(
        PolynomialRealProblem(
            shared.service.formula,
            shared.service.realCount,
            shared.source.numBoolVars,
            sourceRealCount,
            sourceBoolCount,
            emptyMap(),
            emptyMap(),
            semantics = sourceSemantics ?: shared.source.semantics,
        ),
        this,
    )
}

internal fun PolynomialTheoryRequest.resolvedModel(): SharedPolynomialModel =
    requireNotNull(preparedPlan.execution.polynomial) {
        "polynomial request has no prepared completion"
    }.completion

/** Controls for one complete polynomial-real invocation, in native arithmetic units. */
data class PolynomialTheoryParams(
    /** Native arithmetic cap; quadratic execution includes numerical work. Null disables it; zero prevents entry. */
    val maximumWork: Long? = null,
    /** Maximum dense coefficient count; null disables the cap subject to checked dimensions. */
    val maximumDenseCoefficients: Int? = 65536,
    /** Matrix cell ceiling. Minus one uses automatic admission, and null disables both ceilings. */
    val maximumMatrixCells: Long? = PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
    /** Wall-time token retained separately for the common termination reason. */
    val timeout: ExecutionControl = ExecutionControl.Never,
    /** External cooperative token, forwarding native charges once to its meter. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Finite search, heuristic and neighbourhood controls for theory composition. */
    val strategy: PolynomialStrategyParams = PolynomialStrategyParams(),
) {
    init {
        require(maximumWork == null || maximumWork >= 0)
        require(maximumDenseCoefficients == null || maximumDenseCoefficients > 0)
        require(
            maximumMatrixCells == null || maximumMatrixCells >= 0 ||
                maximumMatrixCells == PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
        )
    }
}

/** Native arithmetic counters; these units are separate from open-theory work. */
data class PolynomialTheoryStats(
    /** Number of captured projection polynomials. */
    val projectedPolynomials: Long = 0,
    /** Number of sections and sectors visited during lifting. */
    val liftedCells: Long = 0,
    /** Native coefficient, formula and traversal work charged by the theory. */
    val workSpent: Long = 0,
    /** Eligible dyadic base attempts; null when the producer did not supply this observation. */
    val dyadicAttempts: Long?,
    /** Complete admitted dyadic bases, before original-source witness checking. */
    val dyadicBases: Long?,
    /** Coupled phases stopped at their private native-work boundary, excluding containing stops. */
    val coupledWorkDeclines: Long?,
    /** Private work stops during an eligible dyadic attempt before all payloads were extracted. */
    val dyadicPreExtractionDeclines: Long?,
) {
    /** Construct unobserved native counters. */
    constructor() : this(0, 0, 0, null, null, null, null)

    /** Construct native counters without private witness observations. */
    constructor(
        projectedPolynomials: Long = 0,
        liftedCells: Long = 0,
        workSpent: Long = 0,
    ) : this(projectedPolynomials, liftedCells, workSpent, null, null, null, null)

    /** Copy native counters while retaining private witness observations. */
    fun copy(
        projectedPolynomials: Long = this.projectedPolynomials,
        liftedCells: Long = this.liftedCells,
        workSpent: Long = this.workSpent,
    ): PolynomialTheoryStats = PolynomialTheoryStats(
        projectedPolynomials,
        liftedCells,
        workSpent,
        dyadicAttempts,
        dyadicBases,
        coupledWorkDeclines,
        dyadicPreExtractionDeclines,
    )

    override fun toString(): String {
        val prefix = "PolynomialTheoryStats(projectedPolynomials=$projectedPolynomials, " +
            "liftedCells=$liftedCells, workSpent=$workSpent"
        return if (dyadicAttempts == null && dyadicBases == null && coupledWorkDeclines == null &&
            dyadicPreExtractionDeclines == null
        ) {
            "$prefix)"
        } else {
            "$prefix, dyadicAttempts=$dyadicAttempts, dyadicBases=$dyadicBases, " +
                "coupledWorkDeclines=$coupledWorkDeclines, dyadicPreExtractionDeclines=$dyadicPreExtractionDeclines)"
        }
    }

    override fun hashCode(): Int {
        val native = (31 * projectedPolynomials.hashCode() + liftedCells.hashCode()) * 31 + workSpent.hashCode()
        if (dyadicAttempts == null && dyadicBases == null && coupledWorkDeclines == null &&
            dyadicPreExtractionDeclines == null
        ) {
            return native
        }
        var hash = native
        hash = 31 * hash + (dyadicAttempts?.hashCode() ?: 0)
        hash = 31 * hash + (dyadicBases?.hashCode() ?: 0)
        hash = 31 * hash + (coupledWorkDeclines?.hashCode() ?: 0)
        return 31 * hash + (dyadicPreExtractionDeclines?.hashCode() ?: 0)
    }
}

/** Checked representation resource that prevented completing a polynomial-real invocation. */
enum class PolynomialTheoryResource {
    /** Dense coefficient buffers exceeded the configured count. */
    DenseCoefficients,

    /** A resultant/subresultant matrix exceeded the configured cell count. */
    MatrixCells,

    /** A degree or dimension exceeded the native integer representation. */
    DegreeOverflow,
}

/** Common open-theory verdict with separately scoped native polynomial telemetry. */
data class PolynomialTheoryExecution(
    /** The same SAT, UNSAT or UNKNOWN surface used by the other complete open theories. */
    val result: OpenTheoryResult,
    /** Native polynomial counters, excluding source parsing and frontend publication. */
    val stats: PolynomialTheoryStats,
    /** Representation resource on an incomplete resource-limited result, otherwise null. */
    val resource: PolynomialTheoryResource? = null,
    /** Native owner when the exact source's arithmetic work extends beyond polynomial steps. */
    val nativeWorkScope: String? = null,
    /** Required representation decline reported by that native owner, otherwise null. */
    val nativeResource: String? = null,
    /** Nonlinear integer cell observations, absent when the optional producer is disabled. */
    val integerCells: NonlinearIntegerCellReuseStats? = null,
    /** Nonlinear integer root admission observations, absent when admission is disabled. */
    val integerRoots: NonlinearIntegerRootStats? = null,
    /** Bounded integer residue observations, absent when residue refutation is disabled. */
    val integerResidues: NonlinearIntegerResidueStats? = null,
)

/** Finite-objective optimization with exact polynomial witnesses and separately scoped theory work. */
data class PolynomialOptimizationExecution(
    /** The strategy's incumbent or proof verdict. */
    val result: MinimizeResult,
    /** Native polynomial counters over every conditioned check. */
    val stats: PolynomialTheoryStats,
)

/**
 * Optimize a finite objective while completing continuous coordinates exactly.
 * Continuous objective coefficients are unsupported; heuristic strategies publish incumbents only.
 */
fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): PolynomialOptimizationExecution = minimize(request, objective, params, engine, 1)

/** Optimize a finite polynomial objective using the requested lane count; FIXED retains one worker. */
fun OpenTheoryPipeline.minimize(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialOptimizationExecution = minimizePolynomial(request, objective, params, engine, cores)
    .withSourceSemantics(request.preparedPlan.sourceSemantics)

private fun minimizePolynomial(
    request: PolynomialTheoryRequest,
    objective: LinearObjective,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialOptimizationExecution {
    require(cores > 0)
    val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    val operation = request.preparedPlan.withObjective(objective)
    if (objective.realCoefficientValues.any { it != 0.0 } ||
        !operation.capabilities.admission(engine, ExecutionOperation.OPTIMIZE).runnable
    ) {
        return PolynomialOptimizationExecution(
            MinimizeResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY),
            PolynomialTheoryStats(),
        )
    }
    val shared = request.resolvedModel()
    val scope = PolynomialInvocationScope(
        shared.service, params, concurrent = cores > 1 && engine != FiniteEngine.FIXED,
    )
    val gap = request.gapTolerance?.takeUnless { it.isExact }
    val strategy = if (gap == null) params.strategy else params.strategy.copy(
        backtrack = params.strategy.backtrack.copy(
            optimalityGap = OptimalityGap(gap, integral = true)))
    val completed = PolynomialStrategyAdapters(operation, shared, scope, strategy, stop, cores)
        .minimize(objective, engine)
    val result = when (completed) {
        is MinimizeResult.Optimal -> completed.copy(sample = request.capture(completed.sample))
        is MinimizeResult.BestFound -> completed.copy(sample = request.capture(completed.sample))
        is MinimizeResult.Unbounded -> completed.copy(sample = request.capture(completed.sample))
        else -> completed
    }
    val nativeStopped = scope.stopped
    val reason = when {
        params.timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }
    val published = if (!stop() && !nativeStopped) {
        result
    } else {
        when (result) {
            is MinimizeResult.WithSample -> MinimizeResult.BestFound(
                result.sample, result.objective, reason, result.stats,
            )
            else -> MinimizeResult.Unknown(reason, result.stats)
        }
    }
    return PolynomialOptimizationExecution(published, scope.stats)
}

private fun PolynomialTheoryRequest.capture(sample: Sample): Sample = Sample(
    BooleanArray(problem.sourceBoolCount) { sample.boolValue(it) },
    sample.ints,
    DoubleArray(problem.sourceRealCount) { sample.approximateRealValue(it) },
    algebraicReals = requireNotNull(sample.algebraicReals).take(problem.sourceRealCount),
)

/**
 * Execute a pipeline-selected polynomial source as one complete exact invocation.
 * Only original declared coordinates leave the pipeline; lowering auxiliaries remain private.
 */
fun OpenTheoryPipeline.execute(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams = PolynomialTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): PolynomialTheoryExecution = execute(request, params, engine, 1)

/** Execute a polynomial source using the requested lane count; FIXED retains one worker. */
fun OpenTheoryPipeline.execute(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
): PolynomialTheoryExecution = executePolynomial(request, params, engine, cores)
    .withSourceSemantics(request.preparedPlan.sourceSemantics)

internal fun executePolynomial(
    request: PolynomialTheoryRequest,
    params: PolynomialTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    publication: PolynomialPublicationAttempt? = null,
): PolynomialTheoryExecution {
    require(cores > 0)
    val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    fun incomplete(
        reason: TerminationReason,
        stats: PolynomialTheoryStats,
        searchStats: SolveStats,
    ): PolynomialTheoryExecution = PolynomialTheoryExecution(
        OpenTheoryResult.Unknown(
            reason,
            searchStats.copy(
                run = searchStats.run.copy(timedOut = reason == TerminationReason.Timeout),
            )
        ),
        stats,
    )
    val source = request.problem
    if (!request.preparedPlan.capabilities.admission(engine).runnable) {
        return incomplete(TerminationReason.Unsupported, PolynomialTheoryStats(), SolveStats.EMPTY)
    }
    val shared = request.resolvedModel()
    val scope = PolynomialInvocationScope(
        publication?.service ?: shared.service, params, concurrent = cores > 1 && engine != FiniteEngine.FIXED,
    )
    val solved = PolynomialStrategyAdapters(request.preparedPlan, shared, scope, params.strategy, stop, cores)
        .solve(engine)
    val result = solved.withStats(request.preparationStats(solved.stats))
    var stats = scope.stats
    if (stop()) {
        return incomplete(
            if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled,
            stats,
            result.stats,
        )
    }
    return when (result) {
        is SolveResult.Sat -> {
            val sample = request.reconstructSource(result.assignment, params, scope.cancellation, publication)
            stats = scope.stats
            if (sample == null) return incomplete(
                params.sourceVerificationReason(scope.cancellation), stats, result.stats,
            )
            val assignment = ExactNraAssignment(
                BooleanArray(source.sourceBoolCount) { sample.boolValue(it) },
                List(source.sourceRealCount) { requireNotNull(sample.algebraicReals)[it] },
            )
            val exact = OpenTheoryAssignment.ExactNra(assignment)
            val published = when {
                sample.hasPublishedReals -> OpenTheoryAssignment.Sampled(sample)
                shared.source.numIntVars == 0 -> exact
                else -> OpenTheoryAssignment.Rebuilt(
                    exact,
                    assignment.bools,
                    Array(shared.source.numIntVars) { bigIntOf(sample.intValue(it)) },
                )
            }
            if (stop()) {
                incomplete(
                    params.sourceVerificationReason(scope.cancellation),
                    stats,
                    result.stats,
                )
            } else {
                publication?.accepted = sample
                PolynomialTheoryExecution(OpenTheoryResult.Sat(published, result.stats), stats)
            }
        }

        is SolveResult.Unsat -> PolynomialTheoryExecution(OpenTheoryResult.Unsat(result.stats), stats)

        is SolveResult.Unknown -> incomplete(
            if (scope.stopped) {
                TerminationReason.BudgetExhausted
            } else {
                result.reason
            },
            stats,
            result.stats,
        ).copy(
            resource = scope.resource,
        )
    }
}
