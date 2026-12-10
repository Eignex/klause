package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.RealArrayMinMax
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.closeOpenBounds
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.hasFiniteIntegerRanges
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.componentPlan
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.LpStats
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.validation.marginRow
import com.eignex.klause.solver.validation.readsToleranceSlack
import com.eignex.klause.solver.validation.statesStrictMargin
import com.eignex.klause.solver.validation.strictMargin
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter

/** The solver pipeline selected once from a source [Problem]. */
enum class ProblemPipeline {
    /** Finite search and optimization route. */
    FINITE_CP,

    /** Exact linear relations without integer columns, decided under Boolean search. */
    EXACT_LRA,

    /** Open integer or mixed integer/real linear arithmetic, decided by exact LP and integer branching. */
    EXACT_LIRA,

    /** An open integer side reaches a factor no available theory decides. */
    UNSUPPORTED_OPEN,
}

/** A source model prepared for the finite or complete open-theory pipeline. */
sealed interface SourceProblemRoute {
    /** Captured exact source formula, with no invented factor model or finite declarations. */
    class NativeFormula internal constructor(
        internal val execution: NativeSourceExecution?,
        internal val preparationReason: com.eignex.klause.solver.result.TerminationReason? =
            if (execution == null) com.eignex.klause.solver.result.TerminationReason.Cancelled else null,
    ) : SourceProblemRoute {
        /** Completed native ownership, absent when source preparation was interrupted. */
        val preparedPlan: PreparedSourcePlan? get() = execution?.preparedPlan
    }

    /** Exact polynomial completion beside a finite projection of the shared source model. */
    data class PolynomialTheory(
        /** Source decomposition and exact continuous constraints. */
        val request: PolynomialTheoryRequest,
        /** Original affine source objective, or null for satisfaction. */
        val objective: LinearObjective? = null,
        /** Whether [objective] is maximized. */
        val maximize: Boolean = false,
    ) : SourceProblemRoute {
        /** Shared source preparation used by every polynomial strategy. */
        val preparedPlan: PreparedSourcePlan get() = request.preparedPlan
    }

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

/**
 * Select the same source route as [SourceSetup.prepare]. [boundCancellation] bounds optional deduction and
 * required admission. [routePureRealToTheory] and [routeLinearToTheory] are ignored: source mathematics,
 * objective precision and the source feasibility tolerance determine ownership.
 */
@Suppress("UNUSED_PARAMETER")
fun Problem.pipelineRoute(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    routePureRealToTheory: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    routeLinearToTheory: Boolean = false,
): SourceProblemRoute = sharedPipelineRoute(objective, maximize, boundCancellation, boundCancellation)

/**
 * Select the shared source route and observe bound-probing LP work. [routePureRealToTheory] and
 * [routeLinearToTheory] are ignored.
 */
@Suppress("UNUSED_PARAMETER")
fun Problem.pipelineRoute(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    routePureRealToTheory: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    routeLinearToTheory: Boolean = false,
    onLpStats: (LpStats) -> Unit,
): SourceProblemRoute = sharedPipelineRoute(
    objective,
    maximize,
    boundCancellation,
    boundCancellation,
    onLpStats = onLpStats,
)

/**
 * Select the shared source route with per-invocation factor projection providers. [routePureRealToTheory]
 * and [routeLinearToTheory] are ignored.
 */
@Suppress("UNUSED_PARAMETER")
fun Problem.pipelineRoute(
    providers: FactorProjectionProviders,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    routePureRealToTheory: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    routeLinearToTheory: Boolean = false,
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
 * survive either stop. [routePureRealToTheory] and [routeLinearToTheory] are ignored.
 */
@Suppress("UNUSED_PARAMETER")
fun Problem.pipelineRoute(
    boundCancellation: ExecutionControl,
    preparationCancellation: ExecutionControl,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    routePureRealToTheory: Boolean = false,
    routeLinearToTheory: Boolean = false,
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
    numericalLp: Boolean = semantics.effective.feasibilityTolerance?.isExact == false,
): SourceProblemRoute = pipelineRouteObserved(
    objective, maximize, routePureRealToTheory, boundCancellation, onLpStats,
    false,
    projections.providers, projections, polynomialCancellation = polynomialCancellation,
    preparationCancellation = preparationCancellation,
    numericalLp = numericalLp,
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
    numericalLp: Boolean = semantics.effective.feasibilityTolerance?.isExact == false,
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
    val source = if (requiresPolynomialCompletion(selection)) {
        null
    } else {
        prepareExecutionPlan(this, null, false, false, providers, selection, preparationCancellation)
    }
    val initial = source?.let { objective?.let { objective -> it.withObjective(objective, maximize) } ?: it }
    if (initial?.decline == PreparedPlanDecline.RESOURCE) {
        return SourceProblemRoute.UnsupportedOpen(null, this, initial)
    }
    val lpStats = onLpStats?.let { LpStatsSink(LpRoute.STANDALONE) }
    val boundsStop = if (boundCancellation === preparationCancellation) {
        boundCancellation
    } else {
        boundCancellation or preparationCancellation
    }
    val bounded = proveBounded(boundsStop, lpStats, numericalLp)
    if (lpStats != null) onLpStats(lpStats.snapshot())
    val routed = when (bounded) {
        BoundedRouting.Refuted -> return SourceProblemRoute.Refuted
        is BoundedRouting.Proved -> bounded.problem
    }
    val finiteIntegerRanges = routed.hasFiniteIntegerRanges()
    // Proved bounds decide whether a finite objective range exists, as they do for the finite lane itself.
    val exactObjective = if (routed === this) exactSourceObjective else
        routeLinearToTheory || routed.requiresExactObjectiveRoute(objective, preparationCancellation)
    val projections = selection.forEngineView(routed)
    val reuseInitial = initial != null && routed === this && initial.factorProjections === projections &&
        initial.objective === objective && initial.maximize == maximize
    val stopped = reuseInitial && preparationCancellation()
    val preparationStop = if (stopped) ExecutionControl { true } or preparationCancellation else preparationCancellation
    val nativeFiniteAfterBounds = !exactObjective &&
        routed.nativeFiniteSource(projections, preparationStop)
    // The finite lane states each unconditional strict real row as the closed margin row acceptance and the tolerance
    // search read, so every engine decides the same row, and leaves each real extremum inert for leaf completion to
    // enforce within the slack. At zero tolerance it states the source relations. The view is built only when
    // the finite lane is considered.
    val finite by lazy { routed.withNumericalRealSemantics(preparationStop) ?: routed }
    val finiteProjections by lazy { if (finite === routed) projections else selection.forEngineView(finite) }
    val finiteCompletion = nativeFiniteAfterBounds || (
        finiteIntegerRanges &&
            objective?.realCoefficientValues?.any { it != 0.0 } != true &&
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

        is PreparedExecution.Polynomial -> return SourceProblemRoute.PolynomialTheory(
            arithmetic.polynomialRequest(),
            objective,
            maximize,
        )

        is PreparedExecution.FiniteLinear -> execution

        is PreparedExecution.NonlinearInteger -> return SourceProblemRoute.NativeFormula(
            NativeSourceExecution.IntegerPolynomial(NonlinearIntegerTheoryRequest(execution.source, arithmetic)),
        )

        is PreparedExecution.Transcendental -> error("factor source requires polynomial execution")
    }
    val arithmeticRoute = arithmeticExecution.ownership.theoryPipeline
    val preferExact = exactObjective &&
        (arithmeticRoute == ProblemPipeline.EXACT_LRA || arithmeticRoute == ProblemPipeline.EXACT_LIRA)
    val preferFinite = finiteIntegerRanges && !preferExact &&
        (!routePureRealToTheory || arithmeticRoute != ProblemPipeline.EXACT_LRA) &&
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
        return SourceProblemRoute.Finite(engineProblem, plan, prepared)
    }
    val request = OpenTheoryRequest(engineProblem, objective, maximize, plan, preparedPlan = prepared)
    return if (request.route == ProblemPipeline.UNSUPPORTED_OPEN || request.route == ProblemPipeline.FINITE_CP) {
        SourceProblemRoute.UnsupportedOpen(request.componentPlan.unplaceable, engineProblem, prepared)
    } else {
        SourceProblemRoute.OpenTheory(request)
    }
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

// This model with each unconditional strict real row replaced by its closed margin row and each real extremum
// marked leaf-enforced, or null when it states neither or the tolerance is zero. Each factor read charges [control].
private fun Problem.withNumericalRealSemantics(control: ExecutionControl): Problem? {
    val margin = semantics.effective.feasibilityTolerance.strictMargin()
    if (margin.isZero) return null
    var margined = false
    val rewritten = Array(factors.size) { index ->
        val factor = factors[index]
        control.charge(1)
        if (factor.statesStrictMargin(margin)) {
            margined = true
            val row = factor as Linear
            control.charge(row.size.toLong())
            row.marginRow(margin)
        } else if (factor is RealArrayMinMax) {
            margined = true
            factor.leafEnforcedCopy()
        } else factor
    }
    return if (margined) withFactors(rewritten, impliedFactorMask?.copyOf()) else null
}

// Replaces every open integer side by a bound optimization-based tightening proves.
//
// A model every side of which is proved finite is a finite model the finite lane owns; handing it to the
// exact theory wastes the proof and can spend the whole budget inside one exact reduction.
//
// A partial closure is kept too: [componentPlan] owns a column CP or THEORY by whether its sides are
// stated, and an open column a CP-only factor reads refuses the model outright. Tightening only closes
// sides, so keeping it can move a column to CP or admit a complete fragment, never the reverse.
private fun Problem.proveBounded(
    cancellation: ExecutionControl,
    lpStats: LpStatsSink?,
    numericalLp: Boolean,
): BoundedRouting {
    if (hasFiniteIntegerRanges()) return BoundedRouting.Proved(this)
    // A refutation is an exact decision of the rows, which a source read within a slack does not admit.
    val closed = when (val outcome = closeOpenBounds(cancellation, lpStats,
        refutes = !readsToleranceSlack(), numericalLp = numericalLp)
    ) {
        OpenPresolveResult.Refuted -> return BoundedRouting.Refuted
        is OpenPresolveResult.Tightened -> outcome
    }
    val spec = closed.spec
    // State the proved range as each column's value set, once every side is closed. A source that declared
    // bounds alone leaves `SourceIntDomains` with nothing stated, and the finite lane reads declared value
    // sets throughout — the pre-bake root LP check reaches one before anything has baked. A column still
    // open has no value set to state, so a partial closure travels as the bounds it proved.
    return BoundedRouting.Proved(
        if (spec.hasFiniteIntegerRanges()) spec.withIntDomains(spec.finiteIntDomains()) else spec,
    )
}

private sealed interface BoundedRouting {
    // The model as far as bounding could prove it, which is the model the lane is chosen from.
    class Proved(val problem: Problem) : BoundedRouting

    data object Refuted : BoundedRouting
}

/**
 * Inspect finite and linear component ownership without selecting a source invocation. Prefers finite
 * ownership for bounded integer declarations and performs no source bound closure, unlike
 * [SourceSetup.prepare].
 */
fun Problem.sourceRoute(): ProblemPipeline = componentPlan(preferFinite = hasFiniteIntegerRanges()).theoryPipeline
