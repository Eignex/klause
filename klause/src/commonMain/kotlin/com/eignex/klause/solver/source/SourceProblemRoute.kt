package com.eignex.klause.solver.source

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.portfolio.hasFiniteIntegerRanges
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.presolve.closeOpenBounds
import com.eignex.klause.presolve.linear.withAffineRealLinks
import com.eignex.klause.presolve.linear.withFiniteFloatChoices
import com.eignex.klause.presolve.linear.withIntegerRealImages
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.withPreparationStop
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.TranscendentalTheoryRequest
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.UnplaceableColumn
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.finiteRealCompletionSupported
import com.eignex.klause.solver.plan.finiteRealFactorSupported
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.plan.requiresPolynomialCompletion
import com.eignex.klause.solver.validation.readsToleranceSlack
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.LpStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter

/** A source model prepared for the finite or complete open-theory pipeline. */
sealed interface SourceProblemRoute {
    /** Polynomial completion of real constraints beside any finite factors of the source. */
    data class Polynomial(
        /** Source decomposition and exact continuous constraints. */
        val request: PolynomialTheoryRequest,
        /** What the source is, which fixes its arithmetic and preparation. */
        val form: PolynomialRouteForm,
        /** Original affine source objective, or null for satisfaction or a quadratic objective. */
        val objective: LinearObjective? = null,
        /** Whether the source objective is maximized. */
        val maximize: Boolean = false,
    ) : SourceProblemRoute {
        /** Shared source preparation used by every polynomial strategy. */
        val preparedPlan: PreparedSourcePlan get() = request.preparedPlan
    }

    /** Integer polynomial search over the original, possibly open, integer declarations. */
    class IntegerPolynomial internal constructor(
        /** Original declarations and exact polynomial source formula. */
        val request: NonlinearIntegerTheoryRequest,
    ) : SourceProblemRoute {
        /** Shared source preparation used by every integer polynomial strategy. */
        val preparedPlan: PreparedSourcePlan get() = request.preparedPlan
    }

    /** Exact real functions over their original domains and declarations. */
    class Functions internal constructor(
        /** Original function source. */
        val request: TranscendentalTheoryRequest,
    ) : SourceProblemRoute {
        /** Shared source preparation used by every function strategy. */
        val preparedPlan: PreparedSourcePlan get() = request.preparedPlan
    }

    /** A source whose preparation was interrupted or that no route accepts, with the reason it stays undecided. */
    class Declined internal constructor(
        /** Containing interruption, exhausted resource or missing support. */
        val reason: TerminationReason,
        /** Diagnostic detail, if preparation captured any. */
        val detail: String?,
        /** Execution family of the declined source. */
        val kind: SourceExecutionKind,
    ) : SourceProblemRoute

    /** A fully bounded source model selected for deferred finite-domain preparation. */
    data class Finite(
        /** Canonical logical model retained until deferred finite preparation. */
        val problem: Problem,
        /** Component ownership selected from the same canonical source model. */
        val componentPlan: ComponentPlan,
        /** Shared source preparation retaining the original source identity. */
        val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(preferFinite = true),
    ) : SourceProblemRoute

    /** A supported open source model with its selected theory request. */
    data class OpenTheory(
        /** The complete open-theory request. */
        val request: OpenTheoryRequest,
    ) : SourceProblemRoute {
        /** Shared source preparation used by every open strategy. */
        val preparedPlan: PreparedSourcePlan get() = request.preparedPlan
    }

    /** An open source model for which no complete route exists. */
    data class UnsupportedOpen(
        /** The column and factor that prevented routing, when one specific column caused the refusal. */
        val unplaceable: UnplaceableColumn?,
        /** The model as routing proved it, which local search can still search for a witness. */
        val problem: Problem,
        /** Prepared ownership and explicit completion decline. */
        val preparedPlan: PreparedSourcePlan = problem.prepareExecutionPlan(),
    ) : SourceProblemRoute

    /**
     * Bounding the model's open sides refuted it over its genuinely open ranges, so the unbounded model is
     * `unsat` and no lane needs to run.
     */
    data object Refuted : SourceProblemRoute
}

// Why preparation left the source without a run, or null when the route has an engine to try. An open source that no
// complete route accepts still has a witness search, unless its preparation ran out of budget.
internal val SourceProblemRoute.preparationDecline: TerminationReason?
    get() = when (this) {
        is SourceProblemRoute.Declined -> reason

        is SourceProblemRoute.UnsupportedOpen ->
            TerminationReason.BudgetExhausted.takeIf { preparedPlan.decline == PreparedPlanDecline.RESOURCE }

        else -> null
    }

/**
 * Select the same source route as [SourceSetup.prepare]. Source mathematics, objective precision and the
 * source feasibility tolerance determine ownership. [boundCancellation] bounds optional deduction and
 * required admission.
 */
fun Problem.pipelineRoute(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
): SourceProblemRoute = sharedPipelineRoute(objective, maximize, boundCancellation, boundCancellation)

/** Select the shared source route and observe bound-probing LP work. */
fun Problem.pipelineRoute(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    onLpStats: (LpStats) -> Unit,
): SourceProblemRoute = sharedPipelineRoute(
    objective,
    maximize,
    boundCancellation,
    boundCancellation,
    onLpStats = onLpStats,
)

/** Select the shared source route with per-invocation factor projection providers. */
fun Problem.pipelineRoute(
    providers: FactorProjectionProviders,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    onLpStats: ((LpStats) -> Unit)? = null,
): SourceProblemRoute = sharedPipelineRoute(
    objective,
    maximize,
    boundCancellation,
    boundCancellation,
    providers,
    onLpStats,
)

/**
 * Select the shared source route with separate optional deduction and required admission allowances.
 *
 * [boundCancellation] stops optional deductions. [preparationCancellation] bounds complete source
 * installation and retains the containing invocation's deadline and work allowance. Completed bounds
 * survive either stop.
 */
fun Problem.pipelineRoute(
    boundCancellation: ExecutionControl,
    preparationCancellation: ExecutionControl,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    providers: FactorProjectionProviders = (this as? BakedProblem)?.projectionProviders
        ?: FactorProjectionProviders.Default,
    onLpStats: ((LpStats) -> Unit)? = null,
): SourceProblemRoute = sharedPipelineRoute(
    objective,
    maximize,
    boundCancellation,
    preparationCancellation,
    providers,
    onLpStats,
)

private fun Problem.sharedPipelineRoute(
    objective: LinearObjective?,
    maximize: Boolean,
    boundCancellation: ExecutionControl,
    preparationCancellation: ExecutionControl,
    providers: FactorProjectionProviders? = null,
    onLpStats: ((LpStats) -> Unit)? = null,
): SourceProblemRoute {
    val source = SourceAttachment(this)
    val request = SourceSetupRequest(
        source,
        if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
        FiniteEngine.MIXED,
        objective,
        maximize,
        providers ?: source.providers,
        preparationCancellation,
        boundCancellation,
    )
    return if (onLpStats == null) {
        SourceSetup.prepare(request).route
    } else {
        SourceSetup.prepare(request, onLpStats).route
    }
}

internal fun Problem.pipelineRoute(
    projections: PreparedFactorProjections,
    objective: LinearObjective?,
    maximize: Boolean,
    boundCancellation: ExecutionControl,
    preparationCancellation: ExecutionControl,
    polynomialCancellation: ExecutionControl = preparationCancellation,
    onLpStats: ((LpStats) -> Unit)? = null,
    routePureRealToTheory: Boolean = true,
    allowRealSelectors: Boolean = true,
    nominalFloatOperands: Boolean = false,
    numericalLp: Boolean = semantics.effective.feasibilityTolerance?.isExact == false,
    routeLinearToTheory: Boolean = false,
    spatialSource: QuadraticSourceProblem? = null,
): SourceProblemRoute = pipelineRouteObserved(
    objective, maximize, routePureRealToTheory, boundCancellation, onLpStats,
    routeLinearToTheory,
    projections.providers, projections, polynomialCancellation = polynomialCancellation,
    preparationCancellation = preparationCancellation,
    allowRealSelectors = allowRealSelectors,
    nominalFloatOperands = nominalFloatOperands,
    numericalLp = numericalLp,
    spatialSource = spatialSource,
)

internal fun Problem.pipelineRoute(
    projections: PreparedFactorProjections,
    routePureRealToTheory: Boolean,
    boundCancellation: ExecutionControl,
    polynomialCancellation: ExecutionControl = boundCancellation,
): SourceProblemRoute = pipelineRouteObserved(
    null, false, routePureRealToTheory, boundCancellation, null, false,
    projections.providers, projections, polynomialCancellation,
)

private fun Problem.pipelineRouteObserved(
    objective: LinearObjective?,
    maximize: Boolean,
    routePureRealToTheory: Boolean,
    boundCancellation: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
    routeLinearToTheory: Boolean,
    providers: FactorProjectionProviders = FactorProjectionProviders.Default,
    projectionCapture: PreparedFactorProjections? = null,
    polynomialCancellation: ExecutionControl = boundCancellation,
    preparationCancellation: ExecutionControl = boundCancellation,
    allowRealSelectors: Boolean = true,
    nominalFloatOperands: Boolean = false,
    numericalLp: Boolean = semantics.effective.feasibilityTolerance?.isExact == false,
    spatialSource: QuadraticSourceProblem? = null,
): SourceProblemRoute {
    val selection = projectionCapture ?: providers.prepare(this)
    val exactSourceObjective = routeLinearToTheory || requiresExactObjectiveRoute(objective, preparationCancellation)
    if (!exactSourceObjective && nativeFiniteSource(selection, preparationCancellation)) {
        onLpStats?.invoke(LpStatsSink(LpRoute.STANDALONE).snapshot())
        val prepared = prepareExecutionPlan(
            this,
            objective,
            maximize,
            true,
            providers,
            selection,
            preparationCancellation,
        )
        return if (prepared.decline == PreparedPlanDecline.RESOURCE) {
            SourceProblemRoute.UnsupportedOpen(null, this, prepared)
        } else {
            SourceProblemRoute.Finite(this, requireNotNull(prepared.componentPlan), prepared)
        }
    }
    val source = if (spatialSource != null || requiresPolynomialCompletion(selection)) {
        null
    } else {
        prepareExecutionPlan(this, null, false, false, providers, selection, preparationCancellation)
    }
    val initial = source?.let { objective?.let { objective -> it.withObjective(objective, maximize) } ?: it }
    if (initial?.decline == PreparedPlanDecline.RESOURCE) {
        return SourceProblemRoute.UnsupportedOpen(null, this, initial)
    }
    val boundsStop = boundCancellation.withPreparationStop(preparationCancellation)
    val boundedModel = when (val bounded = probeSourceBounds(boundsStop, onLpStats, numericalLp)) {
        OpenPresolveResult.Refuted -> return SourceProblemRoute.Refuted
        is OpenPresolveResult.Tightened -> bounded.spec.withProvedDomains(this)
    }
    val withChoices = boundedModel.withFiniteFloatChoices(boundsStop, nominalOperands = nominalFloatOperands)
    val base = withChoices ?: boundedModel
    val linked = if (spatialSource == null && !numericalLp && (source != null || withChoices != null)) {
        base.withAffineRealLinks(boundsStop)
    } else null
    val routed = linked ?: base
    if (spatialSource != null) {
        val plan = routed.preparePolynomialExecutionPlan(original = spatialSource, objective = objective,
            maximize = maximize, providers = providers, projections = selection.forEngineView(routed),
            cancellation = polynomialCancellation)
        return if (plan.execution is PreparedExecution.Polynomial) {
            SourceProblemRoute.Polynomial(
                plan.polynomialRequest(), PolynomialRouteForm.FACTOR_MODEL, objective, maximize,
            )
        } else SourceProblemRoute.UnsupportedOpen(null, routed, plan)
    }
    val finiteIntegerRanges = routed.hasFiniteIntegerRanges()
    // Proved bounds decide whether a finite objective range exists, as they do for the finite lane itself.
    val exactObjective = if (routed === this) exactSourceObjective else
        routeLinearToTheory || routed.requiresExactObjectiveRoute(objective, preparationCancellation)
    val projections = if (routed === boundedModel) selection.forEngineView(routed) else selection.forProblem(routed)
    val preserveLinearTheory = routePureRealToTheory && routed.semantics.effective.format == SourceFormat.SMTLIB
    val realCost = objective?.realCoefficientValues?.any { it != 0.0 } == true
    if (finiteIntegerRanges && !exactObjective && !numericalLp && !preserveLinearTheory) {
        val image = routed.withIntegerRealImages(boundsStop)
        if (image != null) {
            routeIntegerRealImage(
                image, selection.forProblem(image), objective, maximize, realCost,
                preparationCancellation, polynomialCancellation,
            )?.let { return it }
        }
    }
    val reuseInitial = initial != null && routed === this && initial.factorProjections === projections &&
        initial.objective === objective && initial.maximize == maximize
    val stopped = reuseInitial && preparationCancellation()
    val preparationStop = if (stopped) ExecutionControl { true } or preparationCancellation else preparationCancellation
    val nativeFiniteAfterBounds = !exactObjective &&
        routed.nativeFiniteSource(projections, preparationStop)
    val numericalView by lazy {
        val lowerChoices = finiteIntegerRanges && allowRealSelectors
        val view = routed.withNumericalRealSemantics(preparationStop, lowerChoices, sourceForRowScale = this)
        val products = if (lowerChoices && routed.semantics.relaxesFeasibility) {
            (view?.problem ?: routed).withIntegerRealImages(boundsStop)
        } else null
        if (products == null) view else NumericalRealView(products, loweredChoices = true)
    }
    val finite by lazy { numericalView?.problem ?: routed }
    val finiteProjections by lazy {
        when {
            finite === routed -> projections
            numericalView?.loweredChoices == true -> selection.forProblem(finite)
            else -> selection.forEngineView(finite)
        }
    }
    val finiteCompletion = nativeFiniteAfterBounds || (
        finiteIntegerRanges &&
            !realCost &&
            routed.requiresPolynomialCompletion(projections) && finite.finiteRealCompletionSupported(finiteProjections)
        )
    val arithmeticStop = if (routed.requiresPolynomialCompletion(projections, preferFinite = finiteCompletion)) {
        polynomialCancellation
    } else {
        preparationStop
    }
    val arithmetic = if (reuseInitial && !stopped) {
        requireNotNull(initial)
    } else {
        routed.prepareExecutionPlan(
            this,
            objective,
            maximize,
            preferFinite = finiteCompletion,
            providers,
            projections,
            arithmeticStop,
        )
    }
    val arithmeticExecution = when (val execution = arithmetic.execution) {
        is PreparedExecution.Declined -> return SourceProblemRoute.UnsupportedOpen(null, routed, arithmetic)

        is PreparedExecution.Polynomial -> return SourceProblemRoute.Polynomial(
            arithmetic.polynomialRequest(),
            PolynomialRouteForm.FACTOR_MODEL,
            objective,
            maximize,
        )

        is PreparedExecution.FiniteLinear -> execution

        is PreparedExecution.NonlinearInteger -> return SourceProblemRoute.IntegerPolynomial(
            NonlinearIntegerTheoryRequest(execution.source, arithmetic),
        )

        is PreparedExecution.Transcendental -> error("factor source requires polynomial execution")
    }
    val arithmeticRoute = arithmeticExecution.ownership.theoryPipeline
    val preferExact = exactObjective &&
        (arithmeticRoute == ProblemPipeline.EXACT_LRA || arithmeticRoute == ProblemPipeline.EXACT_LIRA)
    val routeRealToTheory = routePureRealToTheory &&
        (arithmeticRoute == ProblemPipeline.EXACT_LRA ||
            (arithmeticRoute == ProblemPipeline.EXACT_LIRA && routed.numRealVars > 0 &&
                routed.semantics.effective.format == SourceFormat.SMTLIB))
    val preferFinite = finiteIntegerRanges && !preferExact && !routeRealToTheory &&
        finite.finiteRealCompletionSupported(finiteProjections)
    val prepared = if (preferFinite && (arithmeticRoute != ProblemPipeline.FINITE_CP || finite !== routed)) {
        finite.prepareExecutionPlan(
            this,
            objective,
            maximize,
            preferFinite = true,
            providers,
            finiteProjections,
            preparationStop,
        )
    } else {
        arithmetic
    }
    val engineProblem = if (prepared === arithmetic) routed else finite
    val selected = when (val execution = prepared.execution) {
        is PreparedExecution.Declined -> return SourceProblemRoute.UnsupportedOpen(null, engineProblem, prepared)
        is PreparedExecution.FiniteLinear -> execution
        else -> error("finite preference requires finite/linear execution")
    }
    val plan = selected.ownership
    if (plan.theoryPipeline == ProblemPipeline.FINITE_CP) {
        val rewrite = if (engineProblem !== routed) numericalView?.sourceMapping(this) else null
        return SourceProblemRoute.Finite(engineProblem, plan, prepared.withFiniteSourceMapping(rewrite))
    }
    val request = OpenTheoryRequest(engineProblem, objective, maximize, plan, preparedPlan = prepared)
    return if (request.route == ProblemPipeline.UNSUPPORTED_OPEN || request.route == ProblemPipeline.FINITE_CP) {
        SourceProblemRoute.UnsupportedOpen(request.componentPlan.unplaceable, engineProblem, prepared)
    } else {
        SourceProblemRoute.OpenTheory(request)
    }
}

private fun Problem.routeIntegerRealImage(
    image: Problem,
    projections: PreparedFactorProjections,
    objective: LinearObjective?,
    maximize: Boolean,
    realCost: Boolean,
    preparationCancellation: ExecutionControl,
    polynomialCancellation: ExecutionControl,
): SourceProblemRoute? {
    // A real objective can approach an unattained boundary of a mixed product. Polynomial
    // optimization handles these limits and returns its witness directly in source coordinates.
    val polynomial = realCost && image.requiresPolynomialCompletion(projections)
    if (polynomial) {
        if (image.numIntVars != numIntVars || image.numRealVars != numRealVars) return null
    } else if (!image.finiteRealCompletionSupported(projections)) {
        return null
    }
    val prepared = image.prepareExecutionPlan(
        this, objective, maximize, preferFinite = !polynomial, projections.providers, projections,
        if (polynomial) polynomialCancellation else preparationCancellation,
    )
    if (prepared.execution is PreparedExecution.Polynomial) {
        return SourceProblemRoute.Polynomial(
            prepared.polynomialRequest(), PolynomialRouteForm.FACTOR_MODEL, objective, maximize,
        )
    }
    val plan = prepared.componentPlan ?: return null
    if (plan.theoryPipeline != ProblemPipeline.FINITE_CP) return null
    val rebuild = SourceRebuilds(
        emptyList(),
        sourceIntVars = numIntVars.takeIf { it != image.numIntVars },
        sourceRealVars = numRealVars.takeIf { it != image.numRealVars },
    )
    val mapping = SourceMapping(this, image, TransformationGuarantees.IDENTITY, rebuild)
    return SourceProblemRoute.Finite(image, plan, prepared.withFiniteSourceMapping(mapping))
}

private fun Problem.nativeFiniteSource(projections: PreparedFactorProjections, stop: ExecutionControl): Boolean {
    if (numRealVars != 0 || stop()) return false
    ScanMeter(stop).use { scan ->
        for (variable in 0 until numIntVars) {
            if (!scan.visit(1) || !intBounds.hasLower(variable) || !intBounds.hasUpper(variable)) return false
        }
        for (index in factors.indices) {
            if (!scan.visit(1) || !finiteRealFactorSupported(index, projections)) return false
        }
        return scan.check()
    }
}

internal fun Problem.probeSourceBounds(
    cancellation: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
    numericalLp: Boolean = semantics.effective.feasibilityTolerance?.isExact == false,
): OpenPresolveResult {
    val stats = onLpStats?.let { LpStatsSink(LpRoute.STANDALONE) }
    val result = if (hasFiniteIntegerRanges()) {
        OpenPresolveResult.Tightened(this, closedSides = 0)
    } else {
        // An exact row refutation cannot rule out points admitted by a source tolerance.
        closeOpenBounds(cancellation, stats, refutes = !readsToleranceSlack(), numericalLp = numericalLp)
    }
    if (stats != null) onLpStats(stats.snapshot())
    return result
}

// The finite lane needs value sets even before baking. Partial proofs still let the component plan
// assign newly bounded columns to CP without inventing a value set for an open arithmetic column.
private fun Problem.withProvedDomains(original: Problem): Problem =
    if (this !== original && hasFiniteIntegerRanges()) withIntDomains(finiteIntDomains()) else this

/**
 * Inspect finite and linear component ownership without selecting a source invocation. Prefers finite
 * ownership for bounded integer declarations and performs no source bound closure, unlike
 * [SourceSetup.prepare].
 */
fun Problem.sourceRoute(): ProblemPipeline = componentPlan(preferFinite = hasFiniteIntegerRanges()).theoryPipeline

// The kind follows the formula this request attached, not one derived from its factors during preparation.
internal fun SourceSetupRequest.declined(
    reason: TerminationReason = TerminationReason.Cancelled,
    detail: String? = null,
): SourceProblemRoute.Declined = SourceProblemRoute.Declined(
    reason,
    detail,
    when (source.formula) {
        is AttachedSourceFormula.Linear -> SourceExecutionKind.LINEAR
        is AttachedSourceFormula.IntegerPolynomial -> SourceExecutionKind.NONLINEAR_INTEGER
        is AttachedSourceFormula.Functions -> SourceExecutionKind.FUNCTIONS
        is AttachedSourceFormula.Polynomial, null -> SourceExecutionKind.POLYNOMIAL
    },
)
