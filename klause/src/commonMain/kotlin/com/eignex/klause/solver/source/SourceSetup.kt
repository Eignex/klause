package com.eignex.klause.solver.source

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.encodingPreparationScope
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.sourceOperations
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.solver.withPreparationStop
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl

/** One operation binding over an attached source and its containing preparation allowance. */
class SourceSetupRequest private constructor(
    /** Source identity, interpretation and neutral construction hints. */
    val source: SourceAttachment,
    /** Operation whose execution capabilities are inspected. */
    val operation: ExecutionOperation,
    /** Requested finite strategy, retained when that source route is selected. */
    val engine: FiniteEngine,
    /** Original source objective before consumer-specific direction normalization. */
    val objective: LinearObjective?,
    /** Original maximization direction. */
    val maximize: Boolean,
    /** Source projection providers captured once for this setup. */
    val providers: FactorProjectionProviders,
    /** Containing allowance for required source preparation and native views. */
    val cancellation: ExecutionControl,
    /** Optional deduction allowance, also bounded by [cancellation]. */
    val boundCancellation: ExecutionControl,
    /** Original exact quadratic source objective, when the operation supplies one. */
    val quadraticObjective: QuadraticObjectiveSpec?,
    internal val requiresQuadraticCompletion: Boolean = false,
    /** Opt into exact separation over an absolute-tolerance linear source's accepted set. */
    val linearToleranceEnvelope: Boolean = false,
    /** Score the caller minimizes over original source samples, when the operation supplies one. */
    val callerObjective: Objective? = null,
    // Coordinate frame of the samples the score reads, for a caller holding a compiled schema.
    internal val scoreFrame: Any? = null,
) {
    /** Bind an affine operation or the objective already embedded in a native formula. */
    constructor(
        source: SourceAttachment,
        operation: ExecutionOperation,
        engine: FiniteEngine,
        objective: LinearObjective? = null,
        maximize: Boolean = false,
        providers: FactorProjectionProviders = source.providers,
        cancellation: ExecutionControl = ExecutionControl.Never,
        boundCancellation: ExecutionControl = cancellation,
    ) : this(source, operation, engine, objective, maximize, providers, cancellation, boundCancellation, null)

    /** Bind a linear source with an explicit absolute-tolerance envelope policy. */
    constructor(
        source: SourceAttachment,
        operation: ExecutionOperation,
        engine: FiniteEngine,
        objective: LinearObjective? = null,
        maximize: Boolean = false,
        providers: FactorProjectionProviders = source.providers,
        cancellation: ExecutionControl = ExecutionControl.Never,
        boundCancellation: ExecutionControl = cancellation,
        linearToleranceEnvelope: Boolean,
    ) : this(source, operation, engine, objective, maximize, providers, cancellation, boundCancellation, null,
        linearToleranceEnvelope = linearToleranceEnvelope)

    /** Bind an original exact quadratic objective and direction before native preparation. */
    constructor(
        source: SourceAttachment,
        engine: FiniteEngine,
        quadraticObjective: QuadraticObjectiveSpec,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
        providers: FactorProjectionProviders = source.providers,
        cancellation: ExecutionControl = ExecutionControl.Never,
        boundCancellation: ExecutionControl = cancellation,
    ) : this(
        source, ExecutionOperation.OPTIMIZE, engine, null, sense == ObjectiveSense.MAXIMIZE,
        providers, cancellation, boundCancellation, quadraticObjective,
    )

    /**
     * Bind a caller's score, minimized over the original samples of a factor source without an objective of its own.
     * Only a finite route can search by a score, so execution declines a source that routes elsewhere. A
     * [LinearObjective] keeps its affine structure through its own binding and is refused here.
     */
    constructor(
        source: SourceAttachment,
        engine: FiniteEngine,
        callerObjective: Objective,
        providers: FactorProjectionProviders = source.providers,
        cancellation: ExecutionControl = ExecutionControl.Never,
        boundCancellation: ExecutionControl = cancellation,
    ) : this(source, engine, callerObjective, providers, cancellation, boundCancellation, scoreFrame = null)

    internal constructor(
        source: SourceAttachment,
        engine: FiniteEngine,
        callerObjective: Objective,
        providers: FactorProjectionProviders,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
        scoreFrame: Any?,
    ) : this(
        source, ExecutionOperation.OPTIMIZE, engine, null, false, providers, cancellation, boundCancellation, null,
        callerObjective = callerObjective, scoreFrame = scoreFrame,
    )

    internal constructor(
        source: SourceAttachment,
        engine: FiniteEngine,
        quadraticObjective: QuadraticObjectiveSpec,
        sense: ObjectiveSense,
        providers: FactorProjectionProviders,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
        requiresQuadraticCompletion: Boolean,
    ) : this(
        source, ExecutionOperation.OPTIMIZE, engine, null, sense == ObjectiveSense.MAXIMIZE,
        providers, cancellation, boundCancellation, quadraticObjective, requiresQuadraticCompletion,
    )

    init {
        require(!linearToleranceEnvelope ||
            source.deferredSource != null ||
            (source.formula is AttachedSourceFormula.Linear && source.formula.quadratic == null)
        ) {
            "linear tolerance envelopes require a linear source"
        }
        val embedded = source.embeddedObjectiveSense
        require(callerObjective !is LinearObjective) {
            "a linear objective binds as an affine source objective, not as a caller's score"
        }
        require(embedded == null || (objective == null && quadraticObjective == null && callerObjective == null)) {
            "an embedded source objective cannot be replaced by another objective"
        }
        require(embedded == null || maximize == (embedded == ObjectiveSense.MAXIMIZE)) {
            "embedded source objective direction differs from its operation binding"
        }
        require(
            (operation == ExecutionOperation.OPTIMIZE) ==
                (objective != null || quadraticObjective != null || callerObjective != null || embedded != null),
        ) {
            "optimization and its source objective must be bound together"
        }
        require(
            objective != null || quadraticObjective != null || embedded != null || !maximize,
        ) { "maximization requires a source objective" }
    }

    internal fun withCertifiedProblem(problem: Problem): SourceSetupRequest = SourceSetupRequest(
        source.withFactorProblem(problem), operation, engine, objective, maximize, providers,
        cancellation, boundCancellation, quadraticObjective, requiresQuadraticCompletion, linearToleranceEnvelope,
        callerObjective, scoreFrame,
    )

    internal fun finiteObjective(workingObjective: LinearObjective? = objective): LinearObjective? {
        val selected = workingObjective ?: return null
        if (!maximize) return selected
        require(
            selected.constant != Long.MIN_VALUE &&
                selected.intCoefficientValues.none { it == Long.MIN_VALUE } &&
                selected.boolWeightValues.none { it == Long.MIN_VALUE },
        ) {
            "finite maximization objective cannot be normalized within signed-word coefficients"
        }
        return selected.negated()
    }
}

/** Captures one source route and retains its operation binding for execution. */
object SourceSetup {
    /** Prepare from neutral source data without allocating heuristic worker state. */
    fun prepare(request: SourceSetupRequest): PreparedSourceInvocation = PreparedSourceInvocation(selectRoute(request))

    /** Prepare the same source binding while observing bound-probing LP work. */
    fun prepare(request: SourceSetupRequest, onLpStats: (LpStats) -> Unit): PreparedSourceInvocation =
        PreparedSourceInvocation(selectRoute(request, onLpStats))

    internal fun prepare(request: SourceSetupRequest,
        polynomialCancellation: ExecutionControl): PreparedSourceInvocation =
        PreparedSourceInvocation(selectRoute(request, null, polynomialCancellation))

    internal fun selectRoute(
        request: SourceSetupRequest,
        onLpStats: ((LpStats) -> Unit)? = null,
        polynomialCancellation: ExecutionControl = request.cancellation,
    ): SourceRouteSelection = selectPreparedRoute(
        request,
        request.cancellation.encodingPreparationScope(),
        onLpStats,
        polynomialCancellation,
    )

    private fun selectPreparedRoute(
        request: SourceSetupRequest,
        stop: ExecutionControl,
        onLpStats: ((LpStats) -> Unit)?,
        polynomialCancellation: ExecutionControl,
    ): SourceRouteSelection {
        request.source.deferredSource?.let { deferred ->
            if (stop()) {
                return SourceRouteSelection(request, request.declined(stopReason(stop)), stop)
            }
            return when (val prepared = deferred.prepare(request.source.settings, stop, request.boundCancellation)) {
                is DeferredSourceOutcome.Declined -> {
                    val reason = if (stop()) stopReason(stop) else prepared.reason
                    SourceRouteSelection(request, request.declined(reason, prepared.detail), stop)
                }

                is DeferredSourceOutcome.Refuted -> SourceRouteSelection(request, SourceProblemRoute.Refuted, stop)

                is DeferredSourceOutcome.Ready -> {
                    if (stop()) {
                        return SourceRouteSelection(
                            request, request.declined(stopReason(stop)), stop,
                        )
                    }
                    val attached = request.source.witnessValidators.fold(prepared.attachment) { acc, validator ->
                        acc.withWitnessValidator(validator)
                    }
                    val resolvedRequest = resolveDeferredRequest(request, attached, prepared, stop)
                    selectPreparedRoute(resolvedRequest, stop, onLpStats, polynomialCancellation)
                        .withDeferred(prepared.metadata, prepared.exactObjectiveValue)
                }
            }
        }
        request.source.formula?.let { formula ->
            if (request.callerObjective != null) {
                return SourceRouteSelection(request, request.unscoredRoute(TerminationReason.Unsupported), stop)
            }
            if (formula is AttachedSourceFormula.Linear) {
                formula.quadratic?.let { return prepareNumericalQuadraticSource(request, it, stop, onLpStats) }
                return prepareLinearSource(request, formula.problem, stop, onLpStats)
            }
            val route = prepareNativeSource(request, formula, stop)
            return SourceRouteSelection(request, route, stop)
        }
        val rawProblem = request.source.problem
        val problem = when (val certified = certifyExactRealEqualities(rawProblem, stop)) {
            is ExactRealCertificationOutcome.Certified -> certified.problem
            ExactRealCertificationOutcome.InvalidDomain ->
                return SourceRouteSelection(request, SourceProblemRoute.Refuted, stop)
            is ExactRealCertificationOutcome.Declined ->
                return SourceRouteSelection(
                    request, request.declined(certified.reason, certified.detail), stop,
                )
        }
        val activeRequest = if (problem === rawProblem) request else request.withCertifiedProblem(problem)
        if (problem.factors.any {
                it is com.eignex.klause.factor.arithmetic.ExactRealEquality && it.value.algebraic == null
            }) {
            val exact = if (activeRequest.callerObjective != null) {
                activeRequest.unscoredRoute(TerminationReason.Unsupported)
            } else {
                prepareExactRealSource(activeRequest, stop)
            }
            return SourceRouteSelection(activeRequest, exact, stop)
        }
        val projections = (problem as? BakedProblem)?.factorProjections
            ?.takeIf { it.providers === activeRequest.providers } ?: activeRequest.providers.prepare(problem)
        val polynomialStop = polynomialCancellation.withPreparationStop(stop)
        val exactNormalization = activeRequest.maximize && activeRequest.objective?.let { objective ->
            objective.constant == Long.MIN_VALUE || objective.intCoefficientValues.any { it == Long.MIN_VALUE } ||
                objective.boolWeightValues.any { it == Long.MIN_VALUE }
        } == true
        if (activeRequest.quadraticObjective != null || exactNormalization) {
            return SourceRouteSelection(
                activeRequest,
                prepareFactorQuadratic(activeRequest, projections, polynomialStop, stop, onLpStats),
                stop,
            )
        }
        val weighted = activeRequest.source.weightedClauses
        val units = weighted?.prepareUnitCosts(stop)
        if (weighted != null && units?.definitions != null) {
            units.selectGuardedRoute(activeRequest, weighted, projections, stop)?.let { return it }
        }
        val linearUnits = units?.takeIf { it.problem === problem }?.objective
        val route = problem.pipelineRoute(
            projections = projections,
            objective = activeRequest.objective ?: linearUnits,
            maximize = activeRequest.maximize,
            boundCancellation = activeRequest.boundCancellation,
            preparationCancellation = stop,
            polynomialCancellation = polynomialStop,
            onLpStats = onLpStats,
            // A theory never completes a caller's score, so such a source stays finite wherever its leaves can.
            routePureRealToTheory = activeRequest.callerObjective == null && (
                problem.semantics.effective.feasibilityTolerance?.isExact != false ||
                    activeRequest.operation == ExecutionOperation.ENUMERATE || problem.statesOpenRealComparison()
                ),
            allowRealSelectors = activeRequest.operation in sourceOperations,
            nominalFloatOperands = activeRequest.engine.isWitnessOnly,
        )
        val selected = when {
            activeRequest.callerObjective != null -> activeRequest.scoredRoute(route, stop)
            weighted != null && linearUnits == null && route is SourceProblemRoute.Finite ->
                route.copy(preparedPlan = route.preparedPlan.withWeightedClauses(weighted))
            else -> route
        }
        return SourceRouteSelection(activeRequest, selected, stop)
    }

    private fun resolveDeferredRequest(
        outer: SourceSetupRequest,
        attached: SourceAttachment,
        ready: DeferredSourceOutcome.Ready,
        stop: ExecutionControl,
    ): SourceSetupRequest {
        if (outer.callerObjective != null) {
            require(ready.objective == null && ready.quadraticObjective == null) {
                "an embedded source objective cannot be replaced by another objective"
            }
            return SourceSetupRequest(
                attached, outer.engine, outer.callerObjective, outer.providers, stop, outer.boundCancellation,
                outer.scoreFrame,
            )
        }
        val quadratic = ready.quadraticObjective ?: outer.quadraticObjective
        if (quadratic != null) {
            return SourceSetupRequest(
                attached, outer.engine, quadratic,
                ready.sense ?: if (outer.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE,
                outer.providers, stop, outer.boundCancellation, outer.requiresQuadraticCompletion,
            )
        }
        val embedded = attached.embeddedObjectiveSense
        if (embedded != null) {
            return SourceSetupRequest(
                attached, outer.operation, outer.engine,
                objective = null,
                maximize = embedded == ObjectiveSense.MAXIMIZE,
                providers = outer.providers,
                cancellation = stop,
                boundCancellation = outer.boundCancellation,
                linearToleranceEnvelope = outer.linearToleranceEnvelope,
            )
        }
        val objective = ready.objective ?: outer.objective
        val maximize = ready.sense?.let { it == ObjectiveSense.MAXIMIZE } ?: outer.maximize
        val operation = if (objective != null) ExecutionOperation.OPTIMIZE else outer.operation
        return SourceSetupRequest(
            attached, operation, outer.engine,
            objective = objective,
            maximize = maximize,
            providers = outer.providers,
            cancellation = stop,
            boundCancellation = outer.boundCancellation,
            linearToleranceEnvelope = outer.linearToleranceEnvelope,
        )
    }
}

// The finite search behind [route] bound to a caller's score, or a decline when another procedure owns the source.
private fun SourceSetupRequest.scoredRoute(
    route: SourceProblemRoute,
    stop: ExecutionControl,
): SourceProblemRoute = when (route) {
    is SourceProblemRoute.Finite -> route.copy(preparedPlan = route.preparedPlan.withCallerScore())

    SourceProblemRoute.Refuted -> route

    is SourceProblemRoute.Declined -> unscoredRoute(route.reason)

    is SourceProblemRoute.UnsupportedOpen -> unscoredRoute(
        when {
            route.preparedPlan.decline != PreparedPlanDecline.RESOURCE -> TerminationReason.Unsupported
            stop() -> stopReason(stop)
            else -> TerminationReason.BudgetExhausted
        },
    )

    is SourceProblemRoute.OpenTheory, is SourceProblemRoute.Polynomial, is SourceProblemRoute.IntegerPolynomial,
    is SourceProblemRoute.Functions ->
        unscoredRoute(TerminationReason.Unsupported)
}

private fun SourceSetupRequest.unscoredRoute(reason: TerminationReason): SourceProblemRoute.Declined =
    declined(reason, "a caller's score needs a finite route over a factor source")

private fun stopReason(stop: ExecutionControl): TerminationReason {
    val deadline = stop.deadline()
    return if (deadline != null && deadline.hasPassedNow()) TerminationReason.Timeout else TerminationReason.Cancelled
}

// Whether a relation over reals states an open set: a strict row at zero tolerance, a
// disequality, or a reified row whose false side is a strict complement. The finite lane completes leaves over
// closed sets only, so a supremum such a relation leaves unattained is the linear theory's to report. An
// unconditional strict row with a margin states the closed row `a·x <= b - margin`.
private fun Problem.statesOpenRealComparison(): Boolean {
    val margin = semantics.effective.feasibilityTolerance.strictMargin()
    return factors.any { factor ->
        factor.variables.reals.isNotEmpty() && !factor.statesStrictMargin(margin) &&
            (factor is AllDifferent || factor.linearForm?.rows?.any { row ->
                row.strict || row.relation == LinearOp.NE || row.activator != LinearRow.ALWAYS
            } == true)
    }
}
