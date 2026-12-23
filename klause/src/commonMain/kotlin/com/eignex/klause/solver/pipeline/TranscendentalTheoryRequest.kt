package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Original exact real function source shared by traversal and heuristic neighborhood execution. */
class TranscendentalTheoryRequest internal constructor(
    /** Immutable source declarations, formula and exact function semantics. */
    val problem: TranscendentalProblem,
    /** Captured native-factor ownership and operation admission. */
    val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
) : ExactTheorySatisfactionRequest {
    override fun execute(params: PolynomialTheoryParams, engine: FiniteEngine, cores: Int): PolynomialTheoryExecution {
        require(cores > 0)
        val result = OpenTheoryPipeline.execute(this, TranscendentalTheoryParams(
            maximumWork = params.maximumWork,
            maximumDenseCoefficients = params.maximumDenseCoefficients,
            maximumMatrixCells = params.maximumMatrixCells,
            timeout = params.timeout, cancellation = params.cancellation, strategy = params.strategy,
        ), engine, cores)
        return PolynomialTheoryExecution(result.result, PolynomialTheoryStats(workSpent = result.workSpent),
            nativeWorkScope = "transcendental",
            nativeResource = if (result.representationDeclined) "RepresentationLimit" else null)
    }
}

/** Select source-bound transcendental completion without materializing continuous finite domains. */
fun TranscendentalProblem.pipelineRequest(): TranscendentalTheoryRequest = TranscendentalTheoryRequest(this)

/** Invocation limits and shared strategy controls; limits preserve the original exact source semantics. */
data class TranscendentalTheoryParams(
    /** Cumulative native arithmetic cap across every query and strategy; null leaves it to the caller's budget. */
    val maximumWork: Long? = null,
    /** Conservative rational intermediate bit cap, checked before cross products. */
    val maximumBits: Int = 65536,
    /** Maximum real/integer split depth; null deepens the splits until the caller's budget ends. */
    val maximumDepth: Int? = null,
    /** Dense polynomial relaxation coefficient cap. */
    val maximumDenseCoefficients: Int? = 65536,
    /** Polynomial matrix cell ceiling. Minus one uses automatic admission, and null disables both ceilings. */
    val maximumMatrixCells: Long? = PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
    /** Whole-invocation wall-time token. */
    val timeout: ExecutionControl = ExecutionControl.Never,
    /** External cooperative token, forwarding observed native charges once. */
    val cancellation: ExecutionControl = ExecutionControl.Never,
    /** Shared backtracking, local-search, ALNS and finite pin controls. */
    val strategy: PolynomialStrategyParams = PolynomialStrategyParams(),
    /** Solve-wide node and heuristic instruction allowance. */
    val nodeBudget: NodeBudget? = null,
    /** Invocation-only rational lower bounds on original real output IDs. */
    val realLower: Map<Int, BigFraction> = emptyMap(),
    /** Invocation-only rational upper bounds on original real output IDs. */
    val realUpper: Map<Int, BigFraction> = emptyMap(),
    /** Real lower bounds whose endpoint is excluded. */
    val strictRealLower: Set<Int> = emptySet(),
    /** Real upper bounds whose endpoint is excluded. */
    val strictRealUpper: Set<Int> = emptySet(),
) {
    init {
        require(maximumWork == null || maximumWork >= 0)
        require(maximumBits > 0 && (maximumDepth == null || maximumDepth >= 0))
        require(maximumDenseCoefficients == null || maximumDenseCoefficients > 0)
        require(
            maximumMatrixCells == null || maximumMatrixCells >= 0 ||
                maximumMatrixCells == PolynomialLimits.AUTOMATIC_MATRIX_CELLS,
        )
        require(strictRealLower.all { it in realLower } && strictRealUpper.all { it in realUpper })
    }
}

/** Source-preserving verdict and native arithmetic resource accounting. */
data class TranscendentalTheoryExecution(
    /** Common exact SAT, justified UNSAT or incomplete UNKNOWN result. */
    val result: OpenTheoryResult,
    /** Cumulative native arithmetic steps, separate from strategy decisions and moves. */
    val workSpent: Long,
    /** A required arithmetic representation exceeded its configured capacity. */
    val representationDeclined: Boolean,
)

/**
 * Execute one original exact source. Heuristic neighborhood failures never supply a global refutation;
 * incomplete traversal over unrestricted coordinates retains UNKNOWN.
 */
fun OpenTheoryPipeline.execute(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): TranscendentalTheoryExecution = execute(request, params, engine, 1)

/** Execute retained source workers with explicit parallel lanes; FIXED retains its single worker. */
fun OpenTheoryPipeline.execute(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    cores: Int,
): TranscendentalTheoryExecution {
    require(cores > 0)
    val completion = (request.preparedPlan.execution as? PreparedExecution.Transcendental)?.completion
    val admission = request.preparedPlan.capabilities.admission(engine)
    return (if (request.problem.hasObjective || !admission.runnable ||
        !params.supportsInvocation(engine, completion?.finiteMapping != null)
    ) {
        TranscendentalTheoryExecution(
            OpenTheoryResult.Unknown(if (request.preparedPlan.decline == PreparedPlanDecline.RESOURCE) {
                TerminationReason.BudgetExhausted
            } else TerminationReason.Unsupported, SolveStats.EMPTY), 0, false,
        )
    } else if (engine == FiniteEngine.MIXED || (engine != FiniteEngine.FIXED && cores > 1)) {
        TranscendentalPortfolioInvocation(request, params, engine, cores).execute()
    } else NonlinearRealWorkerAdapter.Transcendental(completion?.problem ?: request.problem, params, engine,
        composition = completion).use { it.execute() })
        .withSourceSemantics(request.problem.semantics)
}

internal fun TranscendentalTheoryParams.supportsInvocation(engine: FiniteEngine, protectFiniteScope: Boolean): Boolean {
    val complete = strategy.backtrack
    val local = strategy.localSearch
    val traversal = engine in setOf(FiniteEngine.BACKTRACK, FiniteEngine.FIXED, FiniteEngine.MIXED)
    val heuristic = engine in setOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS, FiniteEngine.MIXED)
    if (complete.componentFactory != null || complete.toleranceCheck != null) return false
    if (traversal && complete.onEvent != null) return false
    if (protectFiniteScope && (traversal || engine == FiniteEngine.ALNS) && (
            complete.clauseExchange != null || complete.cutExchange != null || complete.pooledIncumbents != null ||
                complete.globalVarBoundSink != null || complete.globalVarLowerSupplier != null ||
                complete.globalVarUpperSupplier != null || complete.globalVarImportSink != null ||
                complete.improvedSolutionSink != null || complete.onEvent != null)
    ) return false
    if (heuristic && (local.onEvent != null || local.initialAssignment != null ||
            local.pooledIncumbents != null || local.lsObjective != null)) return false
    val scopes = listOf(strategy.assumptions, complete.assumptions, local.assumptions)
    if (scopes.any { !it.deductions.isEmpty }) return false
    if (engine == FiniteEngine.MIXED && (!complete.assumptions.isEmpty || !local.assumptions.isEmpty)) return false
    val budgets = listOfNotNull(nodeBudget, complete.nodeBudget, local.nodeBudget)
    return budgets.all { it === budgets.first() }
}
