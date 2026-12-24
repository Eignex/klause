package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.linear.prepareSourceExecution
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.executionKind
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
    val route = invocation.engineRoute
    val declinedPreparation = (route is SourceProblemRoute.Declined ||
        (route is SourceProblemRoute.UnsupportedOpen && route.preparedPlan.decline == PreparedPlanDecline.RESOURCE)) &&
        invocation.linearSource?.independentChecks == null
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
            return SourceRouteRun(
                invocation.engineRoute, bound, observed, validation, bindScope,
            ).executeRoute()
        }
        val result = SourceRouteRun(
            invocation.engineRoute, bound, validation?.callbacks(observed) ?: observed, null, bindScope,
        ).executeRoute()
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
        val open = invocation.engineRoute as? SourceProblemRoute.OpenTheory
        val observedSignature = observed?.modelSignature ?: open?.request?.let { theory ->
            presolvedModelSignature(theory.model, theory.minimizedObjective, infeasible = false)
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
