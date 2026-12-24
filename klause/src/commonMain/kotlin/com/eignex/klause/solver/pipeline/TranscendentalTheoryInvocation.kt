package com.eignex.klause.solver.pipeline

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.SolveStats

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
