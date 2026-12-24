package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.SolveStats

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
