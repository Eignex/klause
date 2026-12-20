package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.closeOpenBounds
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.result.hasActivity
import com.eignex.klause.solver.validation.CheckedLogisticSourceRay
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

/**
 * What the open lane's preparation made of a request, with no theory run.
 *
 * @property model the prepared model over the bounds the closing proved, or the request's own where
 *  nothing fired.
 * @property stats source preparation reductions and effort, including unchanged phases.
 * @property closedSides how many open sides the bound closing proved a bound for.
 * @property infeasible whether preparation refuted the model, which is the model's own verdict.
 */
class OpenPreparation internal constructor(
    val model: Problem,
    val stats: PresolveStats?,
    val closedSides: Int,
    val infeasible: Boolean,
)

/** A complete open-model solve request selected by the orchestration layer. */
class OpenTheoryRequest internal constructor(
    /** Source model whose complete theory route is selected by this pipeline. */
    val model: Problem,
    /** Null requests satisfiability; a value requests optimization. */
    val objective: LinearObjective? = null,
    /** Whether [objective] is maximized rather than minimized. */
    val maximize: Boolean = false,
    // Decomposition of the untransformed `model`, which a frontend routes and renders by. Preparation
    // retains it only for the identical model and projection binding; transformed sources select their own.
    internal val componentPlan: ComponentPlan,
    internal val presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
    internal val solutionSetSensitive: Boolean = false,
    internal val presolveCancellation: ExecutionControl = ExecutionControl.Never,
    // Shared with source passes.
    internal val presolveBudget: PresolveBudget? = null,
    /** Shared ownership preparation, retaining source identity through routing. */
    val preparedPlan: PreparedSourcePlan = model.preparedWithComponents(
        componentPlan, objective = objective, maximize = maximize,
    ),
    internal val linearContext: SourceProofContext? = null,
    private val gapToleranceOverride: OptimalityTolerance? = null,
) {
    /** Build a request and select its source decomposition. */
    constructor(
        model: Problem,
        objective: LinearObjective? = null,
        maximize: Boolean = false,
    ) : this(model, objective, maximize, model.componentPlan())

    /** Complete open-theory route [model] declares, before source-safe preparation transforms it. */
    val route: ProblemPipeline get() = componentPlan.theoryPipeline

    // Every phase below reads minimize-sense coefficients — source presolve pins a column by their sign —
    // so the request's sense is resolved once, here, rather than at each of them.
    internal val minimizedObjective: LinearObjective?
        get() = objective?.let { if (maximize) it.negated() else it }

    internal val gapTolerance: OptimalityTolerance?
        get() = gapToleranceOverride ?: if (linearContext != null) {
            linearContext.semantics?.effective?.optimalityTolerance
        } else preparedPlan.sourceSemantics?.effective?.optimalityTolerance

    /** Return this request with the caller's resolved source-preparation policy. */
    fun withPresolve(
        config: PresolveConfig,
        solutionSetSensitive: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
        budget: PresolveBudget? = null,
    ): OpenTheoryRequest = OpenTheoryRequest(
        model,
        objective,
        maximize,
        componentPlan,
        config,
        solutionSetSensitive,
        cancellation,
        budget,
        preparedPlan,
        linearContext,
        gapToleranceOverride,
    )

    internal fun withPreparedPlan(
        plan: PreparedSourcePlan,
        gapTolerance: OptimalityTolerance? = gapToleranceOverride,
    ): OpenTheoryRequest = OpenTheoryRequest(
        model, objective, maximize, componentPlan, presolveConfig, solutionSetSensitive, presolveCancellation,
        presolveBudget, plan, linearContext, gapTolerance,
    )

    /** Bind the source owner's complete exact affine premises, objective and original-coordinate semantics. */
    fun withLinearAuthority(context: SourceProofContext): OpenTheoryRequest {
        require(objective != null && context.affineObjectiveAvailable)
        require(context.scope.objective?.sense == if (maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE)
        val coordinates = buildSet {
            repeat(preparedPlan.sourceBoolCount) { add(SourceCoordinate(SourceCoordinate.Kind.Boolean, it)) }
            repeat(preparedPlan.sourceIntCount) { add(SourceCoordinate(SourceCoordinate.Kind.Integer, it)) }
            repeat(preparedPlan.sourceRealCount) { add(SourceCoordinate(SourceCoordinate.Kind.Real, it)) }
        }
        require(context.coordinates == coordinates) { "linear authority requires original source coordinates" }
        return OpenTheoryRequest(model, objective, maximize, componentPlan, presolveConfig, solutionSetSensitive,
            presolveCancellation, presolveBudget, preparedPlan, context, gapToleranceOverride)
    }
}

/** The common execution result for a complete open-model request. */
sealed interface OpenTheoryExecution {
    /** Source interpretation captured for this invocation, absent on an unbound execution. */
    val semantics: EffectiveSourceSemantics?

    /** Satisfiability result for a request without an objective. */
    data class Satisfy(
        /** The satisfiability verdict. */
        val result: OpenTheoryResult,
    ) : OpenTheoryExecution {
        override val semantics: EffectiveSourceSemantics? get() = result.semantics
    }

    /** Optimization result for a request with an objective. */
    data class Optimize(
        /** The optimization verdict. */
        val result: OpenTheoryOptimum,
        override val semantics: EffectiveSourceSemantics? = result.semantics,
    ) : OpenTheoryExecution {
        private var retainedPublication: SourceIncumbentPublication? = null
        internal var terminalValueMinimized: Boolean = false
        internal var componentBound: BigFraction? = null
        internal var numericalLogisticRay: CheckedLogisticSourceRay? = null
        internal var numericalRecessionDirection: List<BigFraction>? = null
        internal var numericalNonrationalGapBound: BigFraction? = null

        /** Latest accepted source point and exact value, separate from a terminal's private witness. */
        val acceptedIncumbent: SourceIncumbentPublication? get() = retainedPublication

        internal fun retainPublication(publication: SourceIncumbentPublication?) {
            retainedPublication = publication
        }

        internal fun retainResultMetadata(source: Optimize) {
            retainPublication(source.acceptedIncumbent)
            terminalValueMinimized = source.terminalValueMinimized
            componentBound = source.componentBound
            numericalLogisticRay = source.numericalLogisticRay
            numericalRecessionDirection = source.numericalRecessionDirection
            numericalNonrationalGapBound = source.numericalNonrationalGapBound
        }
    }
}

/** Executes an open-model request without exposing individual theory implementations to callers. */
object OpenTheoryPipeline {
    /**
     * Run what the open lane does before any theory sees the model, and stop: the source-safe passes, then
     * the bound closing. For a caller inspecting a presolve configuration.
     *
     * Inspection only: a pass may resolve a Boolean column away and leave it unconstrained, and the
     * reconstruction that recovers it stays with the preparation. A caller that wants a witness runs
     * [execute], which lifts one before it leaves the route.
     */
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
        val sourceStats = prepared.stats
        val planned = source as? OpenSourcePreparation.Planned
            ?: return OpenPreparation(prepared.problem, sourceStats, closedSides = 0, infeasible = true)
        val lpStats = LpStatsSink(LpRoute.STANDALONE)
        val mark = TimeSource.Monotonic.markNow()
        val closed = planned.model.closeOpenBounds(request.presolveCancellation, lpStats)
        prepared.elapsed += mark.elapsedNow()
        val closingStats = lpStats.snapshot()
        if (closed is OpenPresolveResult.Tightened) {
            prepared.components = planned.plan.factorProjections.forEngineView(closed.spec)
                .independentLayout(request.presolveCancellation, request.presolveBudget).stats
        }
        val stats = if (!closingStats.hasActivity()) {
            prepared.stats
        } else {
            val base = prepared.stats
            base.copy(lpStats = base.lpStats.mergedWith(closingStats))
        }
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

    /**
     * Execute [request] on the open portfolio: its theory route as one arm — the descent when it optimizes — and
     * local-search arms over the source columns beside it, every local-search witness checked against the source
     * model. The arms run on up to [cores] lanes at once.
     */
    fun executePortfolio(
        request: OpenTheoryRequest,
        params: TheoryParams = TheoryParams(),
        cores: Int = 1,
    ): OpenTheoryExecution = executePortfolio(request, params, cores, null)

    /** Run the open portfolio and observe each verified exact source improvement after installation. */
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
    ): OpenTheoryExecution {
        val portfolio = OpenPortfolio(request.model, request, params, seed = params.randomSeed, lanes = cores,
            sourceObjective = values, publication = publication, completeOnly = completeOnly)
        val stop = params.cancellation.includingStop( params.timeout)
        val objective = request.minimizedObjective ?: return OpenTheoryExecution.Satisfy(portfolio.solve(stop))
        return OpenTheoryExecution.Optimize(portfolio.minimize(objective, integralMinimizer(request, objective), stop))
    }

    /**
     * Search [model], an open model no theory decides as a whole. Independent complete fragments can refute it;
     * local search supplies whole-source witnesses and incumbents for [objective], minimized, without optimality.
     * A model of continuous columns alone is searched only when [searchesContinuousOnly].
     */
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
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop( params.timeout)
        val prepared = preparedSource ?: model.prepareExecutionPlan(values?.original, values?.maximize ?: false,
            cancellation = stop)
        if (stop() || prepared.decline == PreparedPlanDecline.RESOURCE) return incompleteOpenExecution(objective,
            if (stop()) params.preparationStopReason(stop) else TerminationReason.BudgetExhausted)
        val portfolio = OpenPortfolio(model, request = null, params, lanes = cores,
            searchesContinuousOnly = searchesContinuousOnly, sourceObjective = values, publication = publication,
            preparedSource = prepared)
        if (objective == null) return OpenTheoryExecution.Satisfy(portfolio.solve(stop))
        return OpenTheoryExecution.Optimize(portfolio.minimize(objective, minimizer = null, stop))
    }

    internal fun engineFor(request: OpenTheoryRequest): OpenTheoryEngine = OpenTheoryEngine(
        request.model,
        request.route,
        request.presolveConfig,
        request.solutionSetSensitive,
        request.presolveCancellation,
        request.presolveBudget,
        request.preparedPlan.factorProjections,
        request.componentPlan,
    )

    /**
     * Execute [request] the way [engine] asks: [FiniteEngine.MIXED] on the open portfolio, the theory beside local
     * search; [FiniteEngine.BACKTRACK] and [FiniteEngine.FIXED] through the theory alone; [FiniteEngine.LOCAL_SEARCH]
     * with exact-coordinate repair alone, which never refutes the model or proves an optimum. [FiniteEngine.ALNS]
     * adaptively selects repair block sizes. A portfolio runs on up to [cores] lanes.
     */
    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int = 1,
    ): OpenTheoryExecution = execute(request, params, engine, cores, null)

    /**
     * Observe verified exact original-source improvements. Callback failures propagate after worker cleanup;
     * the returned optimization retains its latest accepted publication for final rendering.
     */
    fun execute(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = observed(request.preparedPlan.sourceSemantics, onAccepted) { publication ->
        executeObserved(request, params, engine, cores, sourceObjective(request, params), publication)
    }

    private fun executeObserved(
        request: OpenTheoryRequest,
        params: TheoryParams,
        engine: FiniteEngine,
        cores: Int,
        values: OpenSourceObjective?,
        publication: SourcePublicationObserver,
    ): OpenTheoryExecution {
        val operation = if (request.objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!request.preparedPlan.capabilities.admission(engine, operation).runnable) {
            return unsupportedExecution(request.objective)
        }
        val stop = params.cancellation.includingStop(params.timeout)
        val layout = request.componentPlan.factorProjections.independentLayout(stop, request.presolveBudget)
        if (layout.groups.size > 1 && request.linearContext == null) {
            solveOpenBlocks(request, layout, params, engine, cores, values, publication)?.let { return it }
        }
        val whole = when (engine) {
            FiniteEngine.MIXED -> portfolioExecution(request, params, cores, values, publication)
            FiniteEngine.BACKTRACK -> if (cores > 1) {
                portfolioExecution(request, params, cores, values, publication, completeOnly = true)
            } else executeDirect(request, params, values, publication)
            FiniteEngine.FIXED -> executeDirect(request, params, values, publication)
            FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> linearNeighborhoodInvocation(
                request.model, params, request.minimizedObjective, engine == FiniteEngine.ALNS, cores,
                request.preparedPlan, values, publication,
            )
        }
        return whole.mapComponentStats { stats ->
            stats.copy(presolve = (stats.presolve ?: PresolveStats()).copy(components = layout.stats))
        }
    }

    private fun unsupportedExecution(objective: LinearObjective?): OpenTheoryExecution =
        incompleteOpenExecution(objective, TerminationReason.Unsupported)

    /**
     * Search [model], an open model no theory decides as a whole, using [engine]. Complete and mixed execution
     * retain independent arithmetic refutations. Local search supplies checked source witnesses; a complete
     * engine leaves the source undecided when none of its admitted components refutes it.
     */
    fun searchWithoutTheory(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int = 1,
    ): OpenTheoryExecution = searchWithoutTheory(model, params, objective, engine, cores, null)

    /** Observe exact improvements for a heuristic-only minimized objective. */
    fun searchWithoutTheory(
        model: Problem,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution = searchWithoutTheory(model, params, objective, engine, cores, false, onAccepted)

    /**
     * Search a minimized execution objective while publishing its original direction. When [maximize] is true,
     * [objective] is the negated source objective; accepted values restore that source direction.
     */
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

    internal fun searchWithoutTheory(
        preparedSource: PreparedSourcePlan,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        maximize: Boolean = false,
    ): OpenTheoryExecution = searchWithoutTheory(preparedSource, params, objective, engine, maximize, 1, null)

    internal fun searchWithoutTheory(
        preparedSource: PreparedSourcePlan,
        params: TheoryParams,
        objective: LinearObjective?,
        engine: FiniteEngine,
        maximize: Boolean,
        cores: Int,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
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
            heuristicObserved(model, params, objective, engine, cores, values, publication, preparedSource)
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
                    independent, params, objective) { remaining, residual ->
                    if (residual == null) {
                        heuristicSelected(model, remaining, objective, engine, cores, values, publication, prepared)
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
                            solveIndependentFinite(residual, remaining)
                        } else {
                            heuristicSelected(residual.problem, remaining, null, engine, cores, null, publication,
                                residualPlan)
                        }
                    }
                }
            }
        }
        return heuristicSelected(model, params, objective, engine, cores, values, publication, prepared)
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
    ): OpenTheoryExecution {
        val stop = params.cancellation.includingStop(params.timeout)
        if (stop()) return incompleteOpenExecution(objective, params.preparationStopReason(stop))
        val operation = if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE
        if (!prepared.capabilities.admission(engine, operation).runnable) return unsupportedExecution(objective)
        return when (engine) {
            FiniteEngine.MIXED -> heuristicExecution(model, params, objective, cores, false,
                values, publication, prepared)
            FiniteEngine.LOCAL_SEARCH -> heuristicExecution(model, params, objective, cores, true,
                values, publication, prepared)
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> unsupportedExecution(objective)
            FiniteEngine.ALNS -> linearNeighborhoodInvocation(model, params, objective, adaptive = true, cores,
                preparedSource = prepared, sourceObjective = values, publication = publication)
        }
    }

    /** Execute [request] through its selected complete theory route. */
    fun execute(request: OpenTheoryRequest, params: TheoryParams = TheoryParams()): OpenTheoryExecution =
        execute(request, params, null)

    /** Execute the complete theory and observe its verified exact original-source improvements. */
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
    ): OpenTheoryExecution {
        val objective = request.minimizedObjective
        if (objective == null) return OpenTheoryExecution.Satisfy(engineFor(request).solve(params))
        val context = values?.context
        val binding = EngineInvocation(request.preparedPlan, ModelIdentity.of(request.model, objective), objective,
            scope = context?.scope, condition = context?.scope?.condition)
        if (context == null) {
            val integral = integralMinimizer(request, objective)
            if (integral != null) {
                return integral.descent(params).use { descent ->
                    OpenTheoryExecution.Optimize(requireNotNull(descent.runSlice(
                        params.cancellation.includingStop( params.timeout), Long.MAX_VALUE, -1,
                    ) { assignment, _ -> values?.publish(assignment.toSample(request.model, binding), publication) }))
                }
            }
        }
        return RationalTheoryDescent(request.model, objective, params, context,
            publicationInvocation = binding, gapTolerance = request.gapTolerance).use { descent ->
            val result = requireNotNull(descent.runSlice(
                params.cancellation.includingStop( params.timeout), Long.MAX_VALUE, -1,
            ) { incumbent -> values?.publish(incumbent.sample, publication) })
            val authority = descent.linearResult
            val folded = if (authority == null) result.openOptimum(objective, descent.objectiveGapBound)
            else requireNotNull(values).completed(
                authority, params.cancellation.includingStop( params.timeout),
                if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled)
            OpenTheoryExecution.Optimize(folded)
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
        return publication.execute { action(publication) }.also { execution ->
            if (execution is OpenTheoryExecution.Optimize) execution.retainPublication(publication.latest)
        }.withSourceSemantics(semantics)
    }

    /**
     * Whether a source-bound descent can execute [request]'s objective without leaving the admitted theories.
     * Complete affine source capture enables checked bounds, limits and source rays.
     */
    fun canMinimize(request: OpenTheoryRequest): Boolean = request.objective != null &&
        request.preparedPlan.capabilities.admission(ExecutionStrategy.COMPLETE, ExecutionOperation.OPTIMIZE).runnable

    private fun integralMinimizer(request: OpenTheoryRequest, objective: LinearObjective): OpenTheoryMinimizer? {
        if (objective.realCoefficientValues.any { it != 0.0 } ||
            objective.boolWeightValues.any { it != 0L }
        ) return null
        return minimizerFor(request, objective).takeIf { it.decidesEveryRound }
    }

    private fun minimizerFor(request: OpenTheoryRequest, objective: LinearObjective): OpenTheoryMinimizer =
        OpenTheoryMinimizer(
            request.model,
            objective,
            request.presolveConfig,
            request.solutionSetSensitive,
            request.presolveCancellation,
            request.presolveBudget,
            request.preparedPlan.factorProjections,
            request.gapTolerance,
        )
}

internal fun TheoryParams.preparationStopReason(stop: ExecutionControl): TerminationReason =
    if (timeout() || stop.deadline()?.hasPassedNow() == true) TerminationReason.Timeout
    else TerminationReason.Cancelled

internal fun incompleteOpenExecution(objective: LinearObjective?, reason: TerminationReason): OpenTheoryExecution =
    if (objective == null) OpenTheoryExecution.Satisfy(OpenTheoryResult.Unknown(reason, SolveStats.EMPTY))
    else OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(null, null, reason, SolveStats.EMPTY))
