package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.pipeline.linear.prepareSourceExecution
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.preparationDecline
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
    val declinedPreparation = invocation.route.preparationDecline != null &&
        invocation.linearSource?.independentChecks == null
    if (!declinedPreparation && invocation.operation == ExecutionOperation.ENUMERATE &&
        invocation.executionKind !in setOf(SourceExecutionKind.FINITE, SourceExecutionKind.REFUTED)
    ) return invocation.declined(TerminationReason.Unsupported)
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
    // A run that finds and reports its own independent blocks gets no layout here, since a second one would charge the
    // caller and the presolve budget twice.
    val auxiliaryLayout = when {
        declinedPreparation -> null
        kind == SourceExecutionKind.FINITE || kind == SourceExecutionKind.REFUTED -> null
        kind == SourceExecutionKind.LINEAR && invocation.route is SourceProblemRoute.OpenTheory -> null
        invocation.canonicalPolynomial && invocation.arithmetic == SourceArithmetic.EXACT -> null
        kind == SourceExecutionKind.NONLINEAR_INTEGER &&
            invocation.operation == ExecutionOperation.SATISFY &&
            invocation.arithmetic == SourceArithmetic.EXACT -> null
        else -> (invocation.preparedPlan?.factorProjections ?: invocation.linearSource?.independentChecks?.projections)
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
            return SourceRouteRun(
                invocation.route, bound, observed, validation, bindScope,
            ).executeRoute()
        }
        val result = SourceRouteRun(
            invocation.route, bound, validation?.callbacks(observed) ?: observed, null, bindScope,
        ).executeRoute()
        return validation?.qualify(result) ?: result
    }
    val result = if (request.invocation.linearSource != null) {
        executeLinearSource(executionRequest, callbacks, ::executeValidated)
    } else executeValidated(executionRequest, callbacks, null)
    if (kind == SourceExecutionKind.FINITE) return result
    // A function run's presolve is its engine's own, and only its counters tell such a run apart.
    val observed = result.preparationStats ?: result.evidence
        ?.takeIf { it is NativeEvidence.Open && result.work !is RouteWork.Transcendental }?.stats?.presolve
    val config = (request.presolveConfig ?: PresolveConfig.DEFAULT).withTuning(request.tuning.presolve)
    val effort = if (request.presolveBudget == null && observed?.effort != null) {
        observed.effort
    } else config.effortStats(request.presolveBudget, observed?.effort?.elapsed ?: Duration.ZERO)
    val open = invocation.route as? SourceProblemRoute.OpenTheory
    val observedSignature = observed?.modelSignature ?: open?.request?.let { theory ->
        presolvedModelSignature(theory.model, theory.minimizedObjective, infeasible = false)
    }
    return result.withPreparationStats((observed ?: PresolveStats()).copy(
        effort = effort,
        modelSignature = observedSignature,
        components = observed?.components ?: auxiliaryLayout?.stats,
    ))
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
