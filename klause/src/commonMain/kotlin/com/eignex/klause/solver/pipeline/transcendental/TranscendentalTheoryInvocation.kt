package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryRequest
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.stats.SolveStats

// Execute one original exact source. Heuristic neighborhood failures never supply a global refutation;
// incomplete traversal over unrestricted coordinates retains UNKNOWN.
internal fun OpenTheoryPipeline.execute(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
): TranscendentalTheoryExecution = execute(request, params, engine, 1)

internal fun OpenTheoryPipeline.execute(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    cores: Int,
): TranscendentalTheoryExecution = execute(request, params, engine, cores, BnbTuning.DEFAULT)

internal fun OpenTheoryPipeline.execute(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    cores: Int,
    bnbTuning: BnbTuning,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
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
        TranscendentalPortfolioInvocation(
            request, params, engine, cores, bnbTuning, localSearchTuning, backtrackTuning, lpEngineTuning,
        ).execute()
    } else TranscendentalWorkerAdapter(completion?.problem ?: request.problem, params, engine,
        composition = completion, bnbTuning = bnbTuning, localSearchTuning = localSearchTuning,
        backtrackTuning = backtrackTuning, lpEngineTuning = lpEngineTuning).use { it.execute() })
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
