package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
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
import com.eignex.klause.solver.open.startRefusal
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.independentOpenComponents
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.hasActivity
import com.eignex.klause.stats.withComponents
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.includingStop
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope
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

    private fun portfolioExecution(
        request: OpenTheoryRequest,
        params: TheoryParams,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        completeOnly: Boolean = false,
        tuning: EngineTuning = EngineTuning.DEFAULT,
        sourceArms: List<SourceSolveArm> = emptyList(),
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop(params.timeout)

        // The exact theory may defer source preparation to its first portfolio slice. Both levels
        // must submit to the same lanes even when every other arm is already running.
        fun solve(scope: ExecutionScope?): OpenTheoryExecution {
            val source = if (scope == null) request else request.withPresolve(
                request.presolveConfig.withMatrixLanes(cores, scope), request.solutionSetSensitive,
                request.presolveCancellation, request.presolveBudget,
            )
            val portfolio = OpenPortfolio(source.model, source, params, seed = params.randomSeed, lanes = cores,
                sourceObjective = values, publication = publication, completeOnly = completeOnly, tuning = tuning,
                sourceArms = sourceArms, scope = scope)
            val objective = source.minimizedObjective ?: return OpenTheoryExecution.Satisfy(portfolio.solve(stop))
            val optimum = portfolio.minimize(objective, integralMinimizer(source, objective, tuning.lp), stop)
            val evidence = portfolio.provedLimit?.let { OpenEvidence(limitBound = it) } ?: OpenEvidence()
            return OpenTheoryExecution.Optimize(optimum, evidence)
        }
        return if (cores > 1 && request.presolveConfig.analysis != null && !stop.workScheduled) {
            executionScope(cores, ::solve)
        } else {
            solve(null)
        }
    }

    private fun heuristicExecution(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        cores: Int,
        searchesContinuousOnly: Boolean,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        prepared: PreparedSourcePlan,
        tuning: EngineTuning,
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop( params.timeout)
        params.startRefusal(prepared, stop)?.let { return incompleteOpenExecution(objective, it) }
        val portfolio = OpenPortfolio(model, request = null, params, lanes = cores,
            searchesContinuousOnly = searchesContinuousOnly, sourceObjective = values, publication = publication,
            preparedSource = prepared, tuning = tuning)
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
    // through the local-search engine alone, which never refutes the model or proves an optimum; FiniteEngine.ALNS
    // with exact-coordinate adaptive large neighborhood search. A portfolio runs on up to cores lanes, its theory
    // route as one arm — the descent when it optimizes — and local-search arms over the source columns beside it,
    // every local-search witness checked against the source model.
    //
    // onAccepted observes each verified exact original-source improvement after its installation. Callback
    // failures propagate after worker cleanup; the returned optimization retains its latest accepted publication
    // for final rendering.
    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams = TheoryParams(),
        engine: FiniteEngine = FiniteEngine.FIXED,
        cores: Int = 1,
        onAccepted: ((SourceIncumbentPublication) -> Unit)? = null,
        tuning: EngineTuning = EngineTuning.DEFAULT,
        sourceArms: List<SourceSolveArm> = emptyList(),
    ): OpenTheoryExecution = observed(request.preparedPlan.sourceSemantics, onAccepted) { publication ->
        executeObserved(
            request, params, engine, cores, sourceObjective(request, params), publication, tuning,
            sourceArms,
        )
    }

    private fun executeObserved(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        tuning: EngineTuning = EngineTuning.DEFAULT,
        sourceArms: List<SourceSolveArm>,
    ): OpenTheoryExecution {
        val operation = if (request.objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!request.preparedPlan.capabilities.admission(engine, operation).runnable) {
            return unsupportedExecution(request.objective)
        }
        val stop = params.cancellation.includingStop(params.timeout)
        val layout = request.componentPlan.factorProjections.independentLayout(stop, request.presolveBudget)
        if (layout.groups.size > 1 && request.linearContext == null) {
            solveOpenBlocks(
                request, layout, params, engine, cores, values, publication, tuning, sourceArms,
            )?.let { return it }
        }
        val whole = when (engine) {
            FiniteEngine.MIXED -> portfolioExecution(
                request, params, cores, values, publication,
                tuning = tuning, sourceArms = sourceArms,
            )
            FiniteEngine.BACKTRACK -> if (cores > 1) {
                portfolioExecution(request, params, cores, values, publication, completeOnly = true,
                    tuning = tuning, sourceArms = sourceArms)
            } else executeDirect(request, params, values, publication, tuning)
            FiniteEngine.FIXED -> executeDirect(request, params, values, publication, tuning)
            FiniteEngine.LOCAL_SEARCH -> heuristicExecution(
                request.model, params, request.minimizedObjective, cores, searchesContinuousOnly = true,
                values, publication, request.preparedPlan, tuning,
            )
            FiniteEngine.ALNS -> linearNeighborhoodInvocation(
                request.model, params, request.minimizedObjective, cores,
                request.preparedPlan, values, publication, tuning.lp,
            )
        }
        return whole.mapComponentStats { it.withComponents(layout.stats) }
    }

    private fun unsupportedExecution(objective: LinearObjective?): OpenTheoryExecution =
        incompleteOpenExecution(objective, TerminationReason.Unsupported)

    // Search preparedSource, an open model no theory decides as a whole, using engine. Complete and mixed
    // execution retain independent arithmetic refutations. Local search supplies checked source witnesses; a
    // complete engine leaves the source undecided when none of its admitted components refutes it.
    //
    // objective is minimized while its original direction is published: when maximize is true, objective is the
    // negated source objective, and accepted values restore that source direction.
    fun searchWithoutTheory(
        preparedSource: PreparedSourcePlan,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        maximize: Boolean = false,
        cores: Int = 1,
        onAccepted: ((SourceIncumbentPublication) -> Unit)? = null,
        tuning: EngineTuning = EngineTuning.DEFAULT,
    ): OpenTheoryExecution = observed(preparedSource.sourceSemantics, onAccepted) { publication ->
        val stop = params.cancellation.includingStop( params.timeout)
        val refusal = params.startRefusal(preparedSource, stop)
        if (refusal != null) {
            incompleteOpenExecution(objective, refusal)
        } else {
            val values = objective?.let { OpenSourceObjective(it, if (maximize) it.negated() else it, maximize) }
            heuristicObserved(
                requireNotNull(preparedSource.model), params, objective, engine, cores, values, publication,
                preparedSource, tuning,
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
        prepared: PreparedSourcePlan,
        tuning: EngineTuning,
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop( params.timeout)
        if (stop()) return incompleteOpenExecution(objective, params.preparationStopReason(stop))
        params.startRefusal(prepared, stop)?.let { return incompleteOpenExecution(objective, it) }
        if (!engine.isWitnessOnly &&
            prepared.componentPlan?.theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN
        ) {
            val independent = requireNotNull(prepared.factorProjections).independentOpenComponents(stop)
                ?: return incompleteOpenExecution(objective,
                    if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
            if (independent.isNotEmpty()) {
                return checkIndependentComponents(requireNotNull(prepared.factorProjections),
                    independent, params, objective, tuning.lp) { remaining, residual ->
                    if (residual == null) {
                        heuristicSelected(
                            model, remaining, objective, engine, cores, values, publication, prepared,
                            tuning,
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
                            solveIndependentFinite(residual, remaining, tuning)
                        } else {
                            heuristicSelected(residual.problem, remaining, null, engine, cores, null, publication,
                                residualPlan, tuning)
                        }
                    }
                }
            }
        }
        return heuristicSelected(
            model, params, objective, engine, cores, values, publication, prepared, tuning,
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
        tuning: EngineTuning = EngineTuning.DEFAULT,
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop(params.timeout)
        if (stop()) return incompleteOpenExecution(objective, params.preparationStopReason(stop))
        val operation = if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!prepared.capabilities.admission(engine, operation).runnable) return unsupportedExecution(objective)
        return when (engine) {
            FiniteEngine.MIXED -> heuristicExecution(model, params, objective, cores, false,
                values, publication, prepared, tuning)
            FiniteEngine.LOCAL_SEARCH -> heuristicExecution(model, params, objective, cores, true,
                values, publication, prepared, tuning)
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> unsupportedExecution(objective)
            FiniteEngine.ALNS -> linearNeighborhoodInvocation(model, params, objective, cores,
                preparedSource = prepared, sourceObjective = values, publication = publication,
                lpTuning = tuning.lp)
        }
    }

    private fun executeDirect(
        request: OpenTheoryRequest,
        params: TheoryParams,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        tuning: EngineTuning = EngineTuning.DEFAULT,
    ): OpenTheoryExecution {
        val objective = request.minimizedObjective
        if (objective == null) return OpenTheoryExecution.Satisfy(engineFor(request, tuning.lp).solve(params))
        val context = values?.context
        val binding = EngineInvocation(request.preparedPlan, ModelIdentity.of(request.model, objective), objective,
            scope = context?.scope, condition = context?.scope?.condition)
        val stop = params.cancellation.includingStop(params.timeout)
        if (context == null) {
            val integral = integralMinimizer(request, objective, tuning.lp)
            if (integral != null) {
                return integral.descent(params).use { descent ->
                    val outcome = driveToCompletion {
                        descent.runSlice(stop, Long.MAX_VALUE, -1) { assignment, _ ->
                            values?.publish(assignment.toSample(request.model, binding), publication)
                        }
                    }
                    OpenTheoryExecution.Optimize(outcome)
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
            tuning = tuning,
        ).use { descent ->
            val result = driveToCompletion {
                descent.runSlice(stop, Long.MAX_VALUE, -1) { incumbent ->
                    values?.publish(incumbent.sample, publication)
                }
            }
            val authority = descent.linearResult
            val folded = if (authority == null) {
                result.openOptimum(objective, descent.objectiveGapBound, descent.unboundedWitness)
            } else requireNotNull(values).completed(
                authority, stop,
                if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled)
            val evidence = if (authority == null && descent.provedLimit != null) {
                OpenEvidence(limitBound = descent.provedLimit)
            } else OpenEvidence()
            OpenTheoryExecution.Optimize(folded, evidence)
        }
    }

    private inline fun <T : Any> driveToCompletion(step: () -> T?): T {
        while (true) step()?.let { return it }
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
