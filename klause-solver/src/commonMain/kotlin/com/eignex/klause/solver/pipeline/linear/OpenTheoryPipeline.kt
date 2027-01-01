package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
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
import com.eignex.klause.solver.open.OpenTheoryOptimum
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
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal object OpenTheoryPipeline {
    // Run what the open lane does before any theory sees the model, and stop: the source-safe passes, then
    // the bound closing. For a caller inspecting a presolve configuration.
    //
    // Inspection only: a pass may resolve a Boolean column away and leave it unconstrained, and the
    // reconstruction that recovers it stays with the preparation. A caller that wants a witness runs
    // execute, which lifts one before it leaves the route.
    fun prepare(request: OpenTheoryRequest): OpenPreparation {
        val objective = request.minimizedObjective
        val source = request.prepareOpenSource(objective)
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
                stats.copy(modelSignature = presolvedModelSignature(planned.model, objective, true)),
                closedSides = 0,
                infeasible = true,
            )

            is OpenPresolveResult.Tightened -> OpenPreparation(
                closed.spec,
                stats.copy(modelSignature = presolvedModelSignature(closed.spec, objective, false)),
                closed.closedSides,
                infeasible = false,
            )
        }
    }

    private fun heuristicExecution(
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
        when (engine) {
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> return unsupportedExecution(objective)
            FiniteEngine.ALNS -> return linearNeighborhoodInvocation(
                model, params, objective, cores, prepared, values, publication, tuning.lp,
            )
            FiniteEngine.MIXED, FiniteEngine.LOCAL_SEARCH -> Unit
        }
        val stop = params.cancellation.includingStop(params.timeout)
        params.startRefusal(prepared, stop)?.let { return incompleteOpenExecution(objective, it) }
        val portfolio = OpenPortfolio(model, request = null, params, lanes = cores,
            searchesContinuousOnly = engine == FiniteEngine.LOCAL_SEARCH, sourceObjective = values,
            publication = publication, preparedSource = prepared, tuning = tuning)
        if (objective == null) return OpenTheoryExecution.Satisfy(portfolio.solve(stop))
        return OpenTheoryExecution.Optimize(portfolio.minimize(objective, minimizer = null, stop))
    }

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
        val values = sourceObjective(request, params)
        val operation = if (request.objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!request.preparedPlan.capabilities.admission(engine, operation).runnable) {
            return@observed unsupportedExecution(request.objective)
        }
        val stop = params.cancellation.includingStop(params.timeout)
        val layout = request.componentPlan.factorProjections.independentLayout(stop, request.presolveBudget)
        if (layout.groups.size > 1) {
            solveOpenBlocks(
                request, layout, params, engine, cores, values, publication, tuning, sourceArms,
            )?.let { return@observed it }
        }
        val whole = when {
            engine == FiniteEngine.MIXED || (engine == FiniteEngine.BACKTRACK && cores > 1) -> {
                val portfolio = OpenPortfolio(
                    request.model, request, params, seed = params.randomSeed, lanes = cores,
                    sourceObjective = values, publication = publication,
                    completeOnly = engine == FiniteEngine.BACKTRACK,
                    tuning = tuning, sourceArms = sourceArms,
                )
                if (request.objective == null) {
                    OpenTheoryExecution.Satisfy(portfolio.solve(stop))
                } else {
                    val minimizer = OpenTheoryMinimizer(request, tuning.lp)
                    portfolio.minimize(minimizer.objective, minimizer, stop).withEvidence(portfolio.provedLimit)
                }
            }
            engine == FiniteEngine.FIXED || engine == FiniteEngine.BACKTRACK ->
                executeDirect(request, params, values, publication, tuning)
            else -> heuristicExecution(
                request.model, params, request.minimizedObjective, engine, cores, values, publication,
                request.preparedPlan, tuning,
            )
        }
        whole.mapComponentStats { it.withComponents(layout.stats) }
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
        val stop = params.cancellation.includingStop(params.timeout)
        params.startRefusal(preparedSource, stop)?.let { return@observed incompleteOpenExecution(objective, it) }
        val values = objective?.let { OpenSourceObjective(it, if (maximize) it.negated() else it, maximize) }
        val model = requireNotNull(preparedSource.model)
        if (stop()) return@observed incompleteOpenExecution(objective, params.preparationStopReason(stop))
        params.startRefusal(preparedSource, stop)?.let { return@observed incompleteOpenExecution(objective, it) }

        fun selected(
            controls: TheoryParams,
            problem: Problem = model,
            plan: PreparedSourcePlan = preparedSource,
            cost: LinearObjective? = objective,
            source: OpenSourceObjective? = values,
        ): OpenTheoryExecution {
            val cancellation = controls.cancellation.includingStop(controls.timeout)
            if (cancellation()) return incompleteOpenExecution(cost, controls.preparationStopReason(cancellation))
            val operation = if (cost == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
            if (!plan.capabilities.admission(engine, operation).runnable) return unsupportedExecution(cost)
            return heuristicExecution(problem, controls, cost, engine, cores, source, publication, plan, tuning)
        }

        if (engine.isWitnessOnly || preparedSource.componentPlan?.theoryPipeline != ProblemPipeline.UNSUPPORTED_OPEN) {
            return@observed selected(params)
        }
        val projections = requireNotNull(preparedSource.factorProjections)
        val independent = projections.independentOpenComponents(stop)
            ?: return@observed incompleteOpenExecution(objective,
                if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
        if (independent.isEmpty()) return@observed selected(params)
        checkIndependentComponents(projections, independent, params, objective, tuning.lp) { remaining, residual ->
            if (residual == null) return@checkIndependentComponents selected(remaining)
            val component = residual.problem.componentPlan(residual, cancellation = stop)
            if (stop() || component.encodingDecline == EncoderDecline.RESOURCE) {
                return@checkIndependentComponents incompleteOpenExecution(null,
                    if (stop()) remaining.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
            }
            val plan = residual.problem.preparedWithComponents(component)
            if (component.theoryPipeline == ProblemPipeline.FINITE_CP &&
                plan.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable
            ) {
                solveIndependentFinite(residual, remaining, tuning)
            } else {
                selected(remaining, residual.problem, plan, cost = null, source = null)
            }
        }
    }

    private fun executeDirect(
        request: OpenTheoryRequest,
        params: TheoryParams,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
        tuning: EngineTuning = EngineTuning.DEFAULT,
    ): OpenTheoryExecution {
        if (request.objective == null) {
            return OpenTheoryExecution.Satisfy(OpenTheoryEngine(request, tuning.lp).solve(params))
        }
        val minimizer = OpenTheoryMinimizer(request, tuning.lp)
        val objective = minimizer.objective
        val scope = values?.context?.scope
        val binding = EngineInvocation(request.preparedPlan, ModelIdentity.of(request.model, objective), objective,
            scope = scope, condition = scope?.condition)
        val stop = params.cancellation.includingStop(params.timeout)
        return minimizer.descent(params).use { descent ->
            driveToCompletion {
                descent.runSlice(stop, Long.MAX_VALUE, -1) { assignment, _ ->
                    values?.publish(assignment.toSample(request.model, binding), publication)
                }
            }.withEvidence(descent.provedLimit)
        }
    }

    // `limit` is the unattained infimum the run proved.
    private fun OpenTheoryOptimum.withEvidence(limit: BigFraction? = null): OpenTheoryExecution =
        OpenTheoryExecution.Optimize(this, OpenEvidence(
            recessionDirection = (this as? OpenTheoryOptimum.Unbounded)?.direction?.ifEmpty { null },
            limitBound = limit,
        ))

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
}
