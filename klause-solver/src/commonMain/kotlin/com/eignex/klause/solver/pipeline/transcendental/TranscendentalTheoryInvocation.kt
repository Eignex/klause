package com.eignex.klause.solver.pipeline.transcendental
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.strategyRoutePortfolio
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.theory.TranscendentalTheoryExecution
import com.eignex.klause.solver.theory.TranscendentalTheoryParams
import com.eignex.klause.solver.theory.TranscendentalTheoryRequest
import com.eignex.klause.solver.theory.withSourceSemantics
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.kumulant.core.Concurrency

// Execute one original exact source. Heuristic neighborhood failures never supply a global refutation;
// incomplete traversal over unrestricted coordinates retains UNKNOWN.
internal fun OpenTheoryPipeline.execute(
    request: TranscendentalTheoryRequest,
    params: TranscendentalTheoryParams = TranscendentalTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    cores: Int = 1,
    tuning: EngineTuning = EngineTuning.DEFAULT,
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
        executeTranscendentalPortfolio(request, params, engine, cores, tuning)
    } else TranscendentalWorkerAdapter(completion?.problem ?: request.problem, params, engine,
        composition = completion, tuning = tuning).use { it.execute() })
        .withSourceSemantics(request.problem.semantics)
}

private fun executeTranscendentalPortfolio(
    request: TranscendentalTheoryRequest,
    rawParams: TranscendentalTheoryParams,
    engine: FiniteEngine,
    cores: Int,
    tuning: EngineTuning,
): TranscendentalTheoryExecution {
    val params = rawParams.copy(
        realLower = rawParams.realLower.toMap(),
        realUpper = rawParams.realUpper.toMap(),
        strictRealLower = rawParams.strictRealLower.toSet(),
        strictRealUpper = rawParams.strictRealUpper.toSet(),
    )
    val plan = request.preparedPlan
    val completion = (plan.execution as? PreparedExecution.Transcendental)?.completion
    val binding = EngineInvocation(
        plan, ModelIdentity.of(request.problem), sourceAssumptions = params.strategy.assumptions(engine),
    )
    val scope = ArithmeticBudget(
        params.timeout.withAccounting(params.cancellation) or params.cancellation,
        params.maximumWork,
        if (cores > 1) Concurrency.Relaxed else Concurrency.None,
    )
    val workers = ArrayList<TranscendentalWorkerAdapter>()
    val lsArms = LocalSearchCatalog.compatibleArms(
        LocalSearchCatalog.nonlinearArms(Kind.CSP), hasRealColumns = completion == null, linearObjective = true,
    )
    val controls = PortfolioInvocationControls(
        parallelism = cores, seed = params.strategy.portfolioSeed(engine) ?: 0, cancellation = scope,
        nodeBudget = params.nodeBudget ?: params.strategy.nodeBudget, reseedStaleThreshold = 0,
    )
    val result = binding.strategyRoutePortfolio(
        plan.capabilities.admission(engine).portfolioArms(engine), cores, "exact-transcendental", lsArms, { controls },
    ) { spec ->
        spec.factory(binding) { slot ->
            val sp = params.strategy
            val workerParams = params.copy(
                maximumWork = params.maximumWork?.let(slot::nativeAllowance), cancellation = scope,
                nodeBudget = slot.nodeBudget,
                strategy = sp.copy(
                    assumptions = binding.assumptions,
                    backtrack = slot.backtrack(sp.backtrack).copy(
                        assumptions = Assumptions.None,
                        maxInstructions = sp.backtrack.maxInstructions?.let(slot::nativeAllowance),
                    ),
                    localSearch = slot.localSearch(sp.localSearch).copy(assumptions = Assumptions.None),
                    alnsIterations = slot.heuristicAllowance(sp.alnsIterations.toLong()).toInt(),
                ),
            )
            slot.own(TranscendentalWorkerAdapter(
                completion?.problem ?: request.problem, workerParams, spec.strategy.engine, binding, completion, tuning,
            )).also { workers += it }.worker(spec, slot)
        }
    }.use { it.solve(scope) }
    val published = result.openResult(::TranscendentalAssignment) {
        when {
            params.timeout() -> TerminationReason.Timeout
            params.cancellation() -> TerminationReason.Cancelled
            !engine.isWitnessOnly && params.strategy.backtrack.cancellation() -> TerminationReason.Cancelled
            engine.usesLocalSearch && params.strategy.localSearch.cancellation() -> TerminationReason.Cancelled
            else -> TerminationReason.BudgetExhausted
        }
    }
    return TranscendentalTheoryExecution(published, scope.spent, workers.any { it.representationDeclined })
}

internal fun TranscendentalTheoryParams.supportsInvocation(engine: FiniteEngine, protectFiniteScope: Boolean): Boolean {
    val complete = strategy.backtrack
    val local = strategy.localSearch
    val traversal = !engine.isWitnessOnly
    val heuristic = engine.usesLocalSearch
    if (complete.componentFactory != null || complete.toleranceCheck != null) return false
    if (traversal && complete.onEvent != null) return false
    if (protectFiniteScope && (traversal || engine == FiniteEngine.ALNS) && (
            complete.clauseExchange != null || complete.relaxation?.exchangesExternalState == true ||
                complete.pooledIncumbents != null ||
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
