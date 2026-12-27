package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.closeOpenBounds
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.independentOpenComponents
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.hasActivity
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.includingStop
import kotlin.time.TimeSource

internal object OpenTheoryPipeline {
    // Run what the open lane does before any theory sees the model, and stop: the source-safe passes, then
    // the bound closing. For a caller inspecting a presolve configuration.
    //
    // Inspection only: a pass may resolve a Boolean column away and leave it unconstrained, and the
    // reconstruction that recovers it stays with the preparation. A caller that wants a witness runs
    // execute, which lifts one before it leaves the route.
    fun prepare(request: OpenTheoryRequest): OpenPreparation {
        val source = request.model.prepareOpenSource(
            request.minimizedObjective,
            request.presolveConfig,
            request.solutionSetSensitive,
            request.presolveCancellation,
            request.presolveBudget,
            request.preparedPlan.factorProjections,
            capturedPlan = request.componentPlan,
        )
        val prepared = source.prepared
        val planned = source as? OpenSourcePreparation.Planned
            ?: return OpenPreparation(prepared.problem, prepared.stats, closedSides = 0, infeasible = true)
        val lpStats = LpStatsSink(LpRoute.STANDALONE)
        val mark = TimeSource.Monotonic.markNow()
        val closed = planned.model.closeOpenBounds(request.presolveCancellation, lpStats)
        prepared.elapsed += mark.elapsedNow()
        val closingStats = lpStats.snapshot()
        if (closed is OpenPresolveResult.Tightened) {
            prepared.components = planned.plan.factorProjections.forEngineView(closed.spec)
                .independentLayout(request.presolveCancellation, request.presolveBudget).stats
        }
        val base = prepared.snapshotStats(captureSignature = false)
        val stats = if (closingStats.hasActivity()) {
            base.copy(lpStats = base.lpStats.mergedWith(closingStats))
        } else base
        return when (closed) {
            OpenPresolveResult.Refuted -> OpenPreparation(
                planned.model,
                stats.copy(modelSignature = presolvedModelSignature(planned.model, request.minimizedObjective, true)),
                closedSides = 0,
                infeasible = true,
            )

            is OpenPresolveResult.Tightened -> OpenPreparation(
                closed.spec,
                stats.copy(modelSignature = presolvedModelSignature(closed.spec, request.minimizedObjective, false)),
                closed.closedSides,
                infeasible = false,
            )
        }
    }

    // Execute request on the open portfolio: its theory route as one arm — the descent when it optimizes — and
    // local-search arms over the source columns beside it, every local-search witness checked against the source
    // model. The arms run on up to cores lanes at once.
    fun executePortfolio(
        request: OpenTheoryRequest,
        params: TheoryParams = TheoryParams(),
        cores: Int = 1,
    ): OpenTheoryExecution = executePortfolio(request, params, cores, null)

    // Run the open portfolio and observe each verified exact source improvement after installation.
    fun executePortfolio(
        request: OpenTheoryRequest,
        params: TheoryParams,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = observed(request.preparedPlan.sourceSemantics, onAccepted) { publication ->
        executeObserved(request, params, FiniteEngine.MIXED, cores, sourceObjective(request, params), publication)
    }

    private fun portfolioExecution(
        request: OpenTheoryRequest,
        params: TheoryParams,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        completeOnly: Boolean = false,
        bnbTuning: BnbTuning = BnbTuning.DEFAULT,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution {
        val portfolio = OpenPortfolio(request.model, request, params, seed = params.randomSeed, lanes = cores,
            sourceObjective = values, publication = publication, completeOnly = completeOnly, bnbTuning = bnbTuning,
            localSearchTuning = localSearchTuning, lpTuning = lpTuning)
        val stop = params.cancellation.includingStop( params.timeout)
        val objective = request.minimizedObjective ?: return OpenTheoryExecution.Satisfy(portfolio.solve(stop))
        val optimum = portfolio.minimize(objective, integralMinimizer(request, objective, lpTuning), stop)
        val evidence = portfolio.provedLimit?.let { OpenEvidence(limitBound = it) } ?: OpenEvidence()
        return OpenTheoryExecution.Optimize(optimum, evidence)
    }

    // Search model, an open model no theory decides as a whole. Independent complete fragments can refute it;
    // local search supplies whole-source witnesses and incumbents for objective, minimized, without optimality.
    // A model of continuous columns alone is searched only when searchesContinuousOnly.
    fun searchWithoutTheory(
        model: Problem,
        params: TheoryParams = TheoryParams(),
        objective: LinearObjective? = null,
        cores: Int = 1,
        searchesContinuousOnly: Boolean = false,
    ): OpenTheoryExecution = observed(model.semantics, null) { publication ->
        val values = objective?.let { OpenSourceObjective(it) }
        if (searchesContinuousOnly) heuristicExecution(model, params, objective, cores, true, values, publication)
        else heuristicObserved(model, params, objective, FiniteEngine.MIXED, cores, values, publication)
    }

    private fun heuristicExecution(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        cores: Int,
        searchesContinuousOnly: Boolean,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        preparedSource: PreparedSourcePlan? = null,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop( params.timeout)
        val prepared = preparedSource ?: model.prepareExecutionPlan(values?.original, values?.maximize ?: false,
            cancellation = stop)
        if (stop() || prepared.decline == PreparedPlanDecline.RESOURCE) return incompleteOpenExecution(objective,
            if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
        val portfolio = OpenPortfolio(model, request = null, params, lanes = cores,
            searchesContinuousOnly = searchesContinuousOnly, sourceObjective = values, publication = publication,
            preparedSource = prepared, localSearchTuning = localSearchTuning, lpTuning = lpTuning)
        if (objective == null) return OpenTheoryExecution.Satisfy(portfolio.solve(stop))
        return OpenTheoryExecution.Optimize(portfolio.minimize(objective, minimizer = null, stop))
    }

    fun engineFor(
        request: OpenTheoryRequest,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryEngine = OpenTheoryEngine(
        request.model,
        request.route,
        request.presolveConfig,
        request.solutionSetSensitive,
        request.presolveCancellation,
        request.presolveBudget,
        request.preparedPlan.factorProjections,
        request.componentPlan,
        lpTuning,
    )

    // Execute request the way engine asks: FiniteEngine.MIXED on the open portfolio, the theory beside local
    // search; FiniteEngine.BACKTRACK and FiniteEngine.FIXED through the theory alone; FiniteEngine.LOCAL_SEARCH
    // with exact-coordinate repair alone, which never refutes the model or proves an optimum. FiniteEngine.ALNS
    // adaptively selects repair block sizes. A portfolio runs on up to cores lanes.
    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int = 1,
    ): OpenTheoryExecution = execute(request, params, engine, cores, null)

    // Observe verified exact original-source improvements. Callback failures propagate after worker cleanup;
    // the returned optimization retains its latest accepted publication for final rendering.
    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = execute(request, params, engine, cores, onAccepted, BnbTuning.DEFAULT)

    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
        bnbTuning: BnbTuning,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution = observed(request.preparedPlan.sourceSemantics, onAccepted) { publication ->
        executeObserved(
            request, params, engine, cores, sourceObjective(request, params), publication, bnbTuning, localSearchTuning,
            backtrackTuning, lpTuning,
        )
    }

    private fun executeObserved(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        bnbTuning: BnbTuning = BnbTuning.DEFAULT,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution {
        val operation = if (request.objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!request.preparedPlan.capabilities.admission(engine, operation).runnable) {
            return unsupportedExecution(request.objective)
        }
        val stop = params.cancellation.includingStop(params.timeout)
        val layout = request.componentPlan.factorProjections.independentLayout(stop, request.presolveBudget)
        if (layout.groups.size > 1 && request.linearContext == null) {
            solveOpenBlocks(
                request, layout, params, engine, cores, values, publication, bnbTuning, localSearchTuning,
                backtrackTuning, lpTuning,
            )?.let { return it }
        }
        val whole = when (engine) {
            FiniteEngine.MIXED -> portfolioExecution(
                request, params, cores, values, publication,
                bnbTuning = bnbTuning, localSearchTuning = localSearchTuning, lpTuning = lpTuning,
            )
            FiniteEngine.BACKTRACK -> if (cores > 1) {
                portfolioExecution(request, params, cores, values, publication, completeOnly = true,
                    bnbTuning = bnbTuning, localSearchTuning = localSearchTuning, lpTuning = lpTuning)
            } else executeDirect(request, params, values, publication, bnbTuning, lpTuning)
            FiniteEngine.FIXED -> executeDirect(request, params, values, publication, bnbTuning, lpTuning)
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> linearNeighborhoodInvocation(
                request.model, params, request.minimizedObjective, engine == FiniteEngine.ALNS, cores,
                request.preparedPlan, values, publication, lpTuning,
            )
        }
        return whole.mapComponentStats { stats ->
            stats.copy(presolve = (stats.presolve ?: PresolveStats()).copy(components = layout.stats))
        }
    }

    private fun unsupportedExecution(objective: LinearObjective?): OpenTheoryExecution =
        incompleteOpenExecution(objective, TerminationReason.Unsupported)

    // Search model, an open model no theory decides as a whole, using engine. Complete and mixed execution
    // retain independent arithmetic refutations. Local search supplies checked source witnesses; a complete
    // engine leaves the source undecided when none of its admitted components refutes it.
    fun searchWithoutTheory(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int = 1,
    ): OpenTheoryExecution = searchWithoutTheory(model, params, objective, engine, cores, null)

    fun searchWithoutTheory(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = searchWithoutTheory(model, params, objective, engine, cores, false, onAccepted)

    // Search a minimized execution objective while publishing its original direction. When maximize is true,
    // objective is the negated source objective; accepted values restore that source direction.
    fun searchWithoutTheory(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int,
        maximize: Boolean,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = observed(model.semantics, onAccepted) { publication ->
        val values = objective?.let { OpenSourceObjective(it, if (maximize) it.negated() else it, maximize) }
        heuristicObserved(model, params, objective, engine, cores, values, publication)
    }

    fun searchWithoutTheory(
        preparedSource: PreparedSourcePlan,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        maximize: Boolean = false,
    ): OpenTheoryExecution = searchWithoutTheory(preparedSource, params, objective, engine, maximize, 1, null)

    fun searchWithoutTheory(
        preparedSource: PreparedSourcePlan,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        maximize: Boolean,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution = observed(preparedSource.sourceSemantics, onAccepted) { publication ->
        val stop = params.cancellation.includingStop( params.timeout)
        if (stop() || preparedSource.decline == PreparedPlanDecline.RESOURCE) {
            incompleteOpenExecution(
                objective,
                if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted,
            )
        } else {
            val model = requireNotNull(preparedSource.model)
            val values = objective?.let { OpenSourceObjective(it, if (maximize) it.negated() else it, maximize) }
            heuristicObserved(
                model, params, objective, engine, cores, values, publication, preparedSource, localSearchTuning,
                backtrackTuning, lpTuning,
            )
        }
    }

    private fun heuristicObserved(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        preparedSource: PreparedSourcePlan? = null,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop( params.timeout)
        if (stop()) return incompleteOpenExecution(objective, params.preparationStopReason(stop))
        val selected = if (preparedSource == null) model.componentPlan(cancellation = stop) else null
        if (stop() || selected?.encodingDecline == EncoderDecline.RESOURCE ||
            preparedSource?.decline == PreparedPlanDecline.RESOURCE
        ) return incompleteOpenExecution(objective,
            if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
        val prepared = preparedSource ?: model.preparedWithComponents(checkNotNull(selected),
            objective = values?.original, maximize = values?.maximize ?: false)
        if (engine != FiniteEngine.LOCAL_SEARCH && engine != FiniteEngine.ALNS &&
            prepared.componentPlan?.theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN
        ) {
            val independent = requireNotNull(prepared.factorProjections).independentOpenComponents(stop)
                ?: return incompleteOpenExecution(objective,
                    if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
            if (independent.isNotEmpty()) {
                return checkIndependentComponents(requireNotNull(prepared.factorProjections),
                    independent, params, objective, lpTuning) { remaining, residual ->
                    if (residual == null) {
                        heuristicSelected(
                            model, remaining, objective, engine, cores, values, publication, prepared,
                            localSearchTuning, lpTuning,
                        )
                    } else {
                        val selectedResidual = residual.problem.componentPlan(residual, cancellation = stop)
                        if (stop() || selectedResidual.encodingDecline == EncoderDecline.RESOURCE) {
                            return@checkIndependentComponents incompleteOpenExecution(null,
                                if (stop()) remaining.preparationStopReason(stop)
                                else TerminationReason.BudgetExhausted)
                        }
                        val residualPlan = residual.problem.preparedWithComponents(selectedResidual)
                        if (selectedResidual.theoryPipeline == ProblemPipeline.FINITE_CP &&
                            residualPlan.capabilities.admission(
                                FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable
                        ) {
                            solveIndependentFinite(residual, remaining, backtrackTuning, lpTuning)
                        } else {
                            heuristicSelected(residual.problem, remaining, null, engine, cores, null, publication,
                                residualPlan, localSearchTuning, lpTuning)
                        }
                    }
                }
            }
        }
        return heuristicSelected(
            model, params, objective, engine, cores, values, publication, prepared, localSearchTuning, lpTuning,
        )
    }

    private fun heuristicSelected(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        prepared: PreparedSourcePlan,
        localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop(params.timeout)
        if (stop()) return incompleteOpenExecution(objective, params.preparationStopReason(stop))
        val operation = if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!prepared.capabilities.admission(engine, operation).runnable) return unsupportedExecution(objective)
        return when (engine) {
            FiniteEngine.MIXED -> heuristicExecution(model, params, objective, cores, false,
                values, publication, prepared, localSearchTuning, lpTuning)
            FiniteEngine.LOCAL_SEARCH -> heuristicExecution(model, params, objective, cores, true,
                values, publication, prepared, localSearchTuning, lpTuning)
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> unsupportedExecution(objective)
            FiniteEngine.ALNS -> linearNeighborhoodInvocation(model, params, objective, adaptive = true, cores,
                preparedSource = prepared, sourceObjective = values, publication = publication,
                lpTuning = lpTuning)
        }
    }

    fun execute(request: OpenTheoryRequest, params: TheoryParams = TheoryParams()): OpenTheoryExecution =
        execute(request, params, null)

    // Execute the complete theory and observe its verified exact original-source improvements.
    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = observed(request.preparedPlan.sourceSemantics, onAccepted) { publication ->
        executeObserved(request, params, FiniteEngine.FIXED, 1, sourceObjective(request, params), publication)
    }

    private fun executeDirect(
        request: OpenTheoryRequest,
        params: TheoryParams,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        bnbTuning: BnbTuning = BnbTuning.DEFAULT,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryExecution {
        val objective = request.minimizedObjective
        if (objective == null) return OpenTheoryExecution.Satisfy(engineFor(request, lpTuning).solve(params))
        val context = values?.context
        val binding = EngineInvocation(request.preparedPlan, ModelIdentity.of(request.model, objective), objective,
            scope = context?.scope, condition = context?.scope?.condition)
        if (context == null) {
            val integral = integralMinimizer(request, objective, lpTuning)
            if (integral != null) {
                return integral.descent(params).use { descent ->
                    OpenTheoryExecution.Optimize(requireNotNull(descent.runSlice(
                        params.cancellation.includingStop( params.timeout), Long.MAX_VALUE, -1,
                    ) { assignment, _ -> values?.publish(assignment.toSample(request.model, binding), publication) }))
                }
            }
        }
        return RationalTheoryDescent(
            request.model,
            objective,
            params,
            context,
            publicationInvocation = binding,
            gapTolerance = request.gapTolerance,
            bnbTuning = bnbTuning,
            lpTuning = lpTuning,
        ).use { descent ->
            val result = requireNotNull(descent.runSlice(
                params.cancellation.includingStop( params.timeout), Long.MAX_VALUE, -1,
            ) { incumbent -> values?.publish(incumbent.sample, publication) })
            val authority = descent.linearResult
            val folded = if (authority == null) {
                result.openOptimum(objective, descent.objectiveGapBound, descent.unboundedWitness)
            } else requireNotNull(values).completed(
                authority, params.cancellation.includingStop( params.timeout),
                if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled)
            val evidence = if (authority == null && descent.provedLimit != null) {
                OpenEvidence(limitBound = descent.provedLimit)
            } else OpenEvidence()
            OpenTheoryExecution.Optimize(folded, evidence)
        }
    }

    private fun sourceObjective(request: OpenTheoryRequest, params: TheoryParams): OpenSourceObjective? =
        request.objective?.let { original ->
            OpenSourceObjective(requireNotNull(request.minimizedObjective), original,
                request.maximize, request.linearAuthorityContext(params.cancellation.includingStop( params.timeout)),
                params.cancellation.includingStop( params.timeout),
            )
        }

    private fun observed(
        semantics: EffectiveSourceSemantics?,
        callback: ((SourceIncumbentPublication) -> Unit)?,
        action: (SourcePublicationObserver) -> OpenTheoryExecution,
    ): OpenTheoryExecution {
        val publication = SourcePublicationObserver(callback)
        val execution = publication.execute { action(publication) }
        val published = if (execution is OpenTheoryExecution.Optimize) {
            OpenTheoryExecution.Optimize(execution.result,
                execution.evidence.copy(publication = publication.latest), execution.semantics)
        } else execution
        return published.withSourceSemantics(semantics)
    }

    private fun integralMinimizer(
        request: OpenTheoryRequest,
        objective: LinearObjective,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryMinimizer? {
        if (objective.realCoefficientValues.any { it != 0.0 } ||
            objective.boolWeightValues.any { it != 0L }
        ) return null
        return minimizerFor(request, objective, lpTuning).takeIf { it.decidesEveryRound }
    }

    private fun minimizerFor(
        request: OpenTheoryRequest,
        objective: LinearObjective,
        lpTuning: LpTuning = LpTuning.DEFAULT,
    ): OpenTheoryMinimizer =
        OpenTheoryMinimizer(
            request.model,
            objective,
            request.presolveConfig,
            request.solutionSetSensitive,
            request.presolveCancellation,
            request.presolveBudget,
            request.preparedPlan.factorProjections,
            request.gapTolerance,
            lpTuning,
        )
}
