package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionKind
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.execution.executionKind
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.executeNumericalOpenLinear
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.containingDeadline
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import kotlin.time.Duration

/** Execute the captured route and operation while retaining the native result and containing stop. */
fun SourceSetup.execute(
    request: SourceExecutionRequest,
    callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
): SourceExecutionResult {
    val invocation = request.invocation
    val declinedPreparation = (invocation.engineRoute as? SourceProblemRoute.NativeFormula)
        ?.let { it.execution == null && invocation.linearSource?.independentChecks == null } == true
    if (!declinedPreparation && invocation.operation == ExecutionOperation.ENUMERATE &&
        invocation.executionKind !in setOf(SourceExecutionKind.FINITE, SourceExecutionKind.REFUTED)
    ) return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
    val kind = validateSourceExecution(request)
    if (request.prepareOnly && kind == SourceExecutionKind.LINEAR) return prepareSourceExecution(request)
    val validation = request.invocation.source.takeIf {
        kind != SourceExecutionKind.FINITE && it.witnessValidators.isNotEmpty()
    }?.let {
        val controls = listOfNotNull(request.invocation.cancellation, request.theory.cancellation,
            request.theory.timeout, request.polynomial.cancellation, request.polynomial.timeout,
            request.transcendental?.cancellation, request.transcendental?.timeout,
            request.nonlinearInteger?.polynomial?.cancellation, request.nonlinearInteger?.polynomial?.timeout)
        val owner = controls.firstOrNull { control -> control.accounting != null } ?: ExecutionControl.Never
        val stop = controls.fold(ExecutionControl.Never.withAccounting(owner)) { joined, control ->
            joined.includingStop(control)
        }
        SourceWitnessPublication(it, stop)
    }
    val auxiliaryLayout = when {
        kind == SourceExecutionKind.FINITE || kind == SourceExecutionKind.REFUTED -> null
        kind == SourceExecutionKind.LINEAR && invocation.engineRoute is SourceProblemRoute.OpenTheory -> null
        invocation.canonicalPolynomial && !invocation.source.semantics.relaxesFeasibility -> null
        kind == SourceExecutionKind.NONLINEAR_INTEGER &&
            invocation.operation == ExecutionOperation.SATISFY &&
            invocation.arithmetic == SourceArithmetic.EXACT -> null
        else -> (invocation.enginePlan?.factorProjections ?: invocation.linearSource?.independentChecks?.projections)
            ?.independentLayout(invocation.cancellation.includingStop(request.theory.cancellation)
                .includingStop(request.theory.timeout), request.presolveBudget)
    }
    val executionRequest = validation?.let { request.withValidationCancellation(it.stop) } ?: request
    fun executeValidated(
        bound: SourceExecutionRequest,
        observed: SourceExecutionCallbacks,
        bindScope: ((ExecutionControl, Boolean) -> Unit)?,
    ): SourceExecutionResult {
        if (kind == SourceExecutionKind.FUNCTIONS && invocation.operation == ExecutionOperation.OPTIMIZE) {
            return executeCapturedSource(bound, observed, bindScope, validation)
        }
        val result = executeCapturedSource(bound, validation?.callbacks(observed) ?: observed, bindScope)
        return validation?.qualify(result) ?: result
    }
    val result = if (request.invocation.linearSource != null) {
        executeLinearSource(executionRequest, callbacks, ::executeValidated)
    } else executeValidated(executionRequest, callbacks, null)
    if (kind != SourceExecutionKind.FINITE) {
        val observed = result.preparationStats ?: when (result) {
            is SourceExecutionResult.Linear -> when (val execution = result.result) {
                is OpenTheoryExecution.Satisfy -> execution.result.stats.presolve
                is OpenTheoryExecution.Optimize -> execution.result.stats.presolve
            }
            is SourceExecutionResult.Polynomial -> result.result.result.stats.presolve
            else -> null
        }
        val config = request.presolveConfig ?: PresolveConfig.DEFAULT
        val effort = if (request.presolveBudget == null && observed?.effort != null) {
            observed.effort
        } else config.effortStats(request.presolveBudget, observed?.effort?.elapsed ?: Duration.ZERO)
        val observedSignature = observed?.modelSignature ?: when (val route = invocation.engineRoute) {
            is SourceProblemRoute.OpenTheory -> presolvedModelSignature(
                route.request.model, route.request.minimizedObjective, infeasible = false,
            )
            else -> null
        }
        result.preparationStats = (observed ?: PresolveStats()).copy(
            effort = effort,
            modelSignature = observedSignature,
            components = observed?.components ?: auxiliaryLayout?.stats,
        )
    }
    return result
}

private fun validateSourceExecution(request: SourceExecutionRequest): SourceExecutionKind {
    val invocation = request.invocation
    val kind = invocation.executionKind
    if (invocation.operation !in setOf(
            ExecutionOperation.SATISFY,
            ExecutionOperation.OPTIMIZE,
            ExecutionOperation.ENUMERATE,
        )
    ) {
        throw PipelineConfigException("source execution does not support ${invocation.operation} on $kind")
    }
    require(request.nonlinearInteger == null || kind == SourceExecutionKind.NONLINEAR_INTEGER) {
        "native integer controls require their captured integer source"
    }
    require(request.transcendental == null || kind == SourceExecutionKind.FUNCTIONS) {
        "native function controls require their captured function source"
    }
    return kind
}

private fun executeCapturedSource(
    request: SourceExecutionRequest,
    callbacks: SourceExecutionCallbacks,
    bindScope: ((ExecutionControl, Boolean) -> Unit)? = null,
    validation: SourceWitnessPublication? = null,
): SourceExecutionResult {
    val invocation = request.invocation
    val kind = invocation.executionKind
    val engine = invocation.request.engine
    val route = invocation.engineRoute
    return when (route) {
        is SourceProblemRoute.NativeFormula -> executeNativeSource(request, route, callbacks, validation)

        is SourceProblemRoute.Finite -> {
            val shape = invocation.finiteShape()
            val finite = request.finiteRequest?.invoke(shape)
                ?: throw PipelineConfigException("finite source execution requires its typed finite controls")
            require(finite.shape === shape) { "finite execution belongs to a different source invocation" }
            invocation.requireFiniteExecution(finite.shape, finite.engine, finite.operation)
            require(request.observers.onRootPoint == null || (finite.cores == 1 && !finite.prepareOnly)) {
                "root point observation requires a single-core finite solve"
            }
            bindScope?.invoke(
                finite.cancellation or ExecutionControl { finite.deadlineExceeded() },
                finite.toleranceCheck == null,
            )
            val result = FinitePipeline.solve(finite, callbacks.finite, finite.lpSolveContext,
                if (invocation.requestsFiniteNumericalCompanions || invocation.requestsNumericalJointRepair) {
                    request.theory.boundTo(invocation)
                } else null,
                request.observers.onLpQuery, request.observers.onGuidance, request.observers.onJointRepair,
                request.observers.onSession, request.observers.onRootPoint)
            SourceExecutionResult.Finite(invocation, result)
        }

        is SourceProblemRoute.OpenTheory -> {
            val params = request.theory.boundTo(invocation)
            if (invocation.arithmetic == SourceArithmetic.NUMERICAL) {
                val result = executeNumericalOpenLinear(invocation, route.request, params, callbacks.onLinearIncumbent)
                return SourceExecutionResult.Linear(invocation, result)
            }
            if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
                return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
            }
            // Native workers own the lowered view; the linear source stays with the invocation to qualify claims.
            val native = if (invocation.linearSource == null) route.request else
                route.request.withPreparedPlan(route.preparedPlan.linearWorkingPlan(),
                    requireNotNull(invocation.linearSource).workingGapTolerance())
            val result = if (kind == SourceExecutionKind.HEURISTIC) {
                executeSourceHeuristic(invocation, native.preparedPlan, params, request.cores, callbacks)
            } else {
                val prepared = native.withPresolve(
                    request.presolveConfig ?: route.request.presolveConfig,
                    cancellation = route.request.presolveCancellation.withAccounting(
                        if (request.presolveBudget !=
                            null
                        ) {
                            request.presolveCancellation
                        } else {
                            route.request.presolveCancellation
                        },
                    ).includingStop(request.presolveCancellation).includingStop(
                        invocation.cancellation),
                    budget = request.presolveBudget ?: route.request.presolveBudget,
                )
                OpenTheoryPipeline.execute(prepared, params, engine, request.cores, callbacks.onLinearIncumbent)
            }
            SourceExecutionResult.Linear(invocation, result)
        }

        is SourceProblemRoute.PolynomialTheory -> {
            val original = if (invocation.linearSource == null) {
                route.request
            } else {
                PolynomialTheoryRequest(
                    route.request.problem,
                    route.preparedPlan.linearWorkingPlan(),
                    gapTolerance = requireNotNull(invocation.linearSource).workingGapTolerance(),
                )
            }
            executePolynomialSource(request, original, invocation.workingLinearObjective, null, callbacks)
        }

        is SourceProblemRoute.UnsupportedOpen -> {
            if (invocation.arithmetic == SourceArithmetic.UNSUPPORTED) {
                return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
            }
            SourceExecutionResult.Linear(
                invocation,
                executeSourceHeuristic(
                    invocation,
                    route.preparedPlan.linearWorkingPlan(),
                    request.theory.boundTo(invocation),
                    request.cores,
                    callbacks,
                ),
            )
        }

        SourceProblemRoute.Refuted -> SourceExecutionResult.Refuted(invocation)
    }
}

private fun executeSourceHeuristic(
    invocation: PreparedSourceInvocation,
    plan: PreparedSourcePlan,
    params: TheoryParams,
    cores: Int,
    callbacks: SourceExecutionCallbacks,
): OpenTheoryExecution = OpenTheoryPipeline.searchWithoutTheory(
    plan,
    params,
    invocation.request.finiteObjective(invocation.workingLinearObjective),
    invocation.request.engine,
    invocation.maximizeSourceObjective,
    cores,
    callbacks.onLinearIncumbent,
)

internal fun TheoryParams.boundTo(invocation: PreparedSourceInvocation): TheoryParams = copy(
    cancellation = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else invocation.cancellation,
    ).includingStop( invocation.cancellation),
    timeout = timeout.includingStop( invocation.containingDeadline(timeout)),
)
