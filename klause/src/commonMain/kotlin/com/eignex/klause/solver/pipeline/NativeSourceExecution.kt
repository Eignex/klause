package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.pipeline.finite.SourceWitnessPublication
import com.eignex.klause.solver.pipeline.integer.execute
import com.eignex.klause.solver.pipeline.integer.minimize
import com.eignex.klause.solver.pipeline.integer.numericalProjection
import com.eignex.klause.solver.pipeline.integer.optimizeNumerically
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.checkIndependentComponents
import com.eignex.klause.solver.pipeline.polynomial.PolynomialRouteExecution
import com.eignex.klause.solver.pipeline.polynomial.boundTo
import com.eignex.klause.solver.pipeline.polynomial.executePolynomialRoute
import com.eignex.klause.solver.pipeline.transcendental.asQuadraticExecution
import com.eignex.klause.solver.pipeline.transcendental.execute
import com.eignex.klause.solver.pipeline.transcendental.optimizeTranscendental
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.source.NativeSourceExecution
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

internal fun executeNativeSource(
    request: SourceExecutionRequest,
    route: SourceProblemRoute.NativeFormula,
    callbacks: SourceExecutionCallbacks,
    validation: SourceWitnessPublication? = null,
): SourceExecutionResult {
    val invocation = request.invocation
    val native = route.execution
    if (native == null) {
        val independent = invocation.linearSource?.independentChecks
        if (independent != null) {
            val params = request.theory.boundTo(invocation)
            val objective = invocation.workingLinearObjective
            val result = checkIndependentComponents(independent.projections, independent.components,
                params, objective) { remaining, _ ->
                val stop = remaining.cancellation.includingStop(remaining.timeout)
                incompleteOpenExecution(objective,
                    if (stop()) remaining.preparationStopReason(stop) else TerminationReason.Unsupported)
            }
            return SourceExecutionResult.Linear(invocation, result)
        }
        val reason = when {
            invocation.nativeDeadline()() -> TerminationReason.Timeout
            route.preparationReason != null -> route.preparationReason
            invocation.cancellation() -> TerminationReason.Cancelled
            else -> error("declined native source route requires a preparation reason")
        }
        return SourceExecutionResult.Declined(invocation, reason)
    }
    native.preparedPlan.decline?.let { decline ->
        return SourceExecutionResult.Declined(
            invocation,
            when {
                invocation.nativeDeadline()() -> TerminationReason.Timeout
                invocation.cancellation() -> TerminationReason.Cancelled
                decline == PreparedPlanDecline.RESOURCE -> TerminationReason.BudgetExhausted
                else -> TerminationReason.Unsupported
            },
        )
    }
    val numericalInteger = native is NativeSourceExecution.IntegerPolynomial &&
        (invocation.operation == ExecutionOperation.SATISFY ||
            (invocation.sourceObjective != null && native.request.numericalProjection != null))
    if (invocation.source.semantics.relaxesFeasibility && invocation.linearSource?.acceptedModelExact != true &&
        !numericalInteger
    ) {
        return SourceExecutionResult.Declined(invocation, TerminationReason.Unsupported)
    }
    val engine = invocation.request.engine
    val sense = if (invocation.maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    val quadratic = invocation.sourceQuadraticObjective
    val affine = invocation.sourceObjective
    return when (native) {
        is NativeSourceExecution.Polynomial ->
            executePolynomialSource(request, native.request, affine, quadratic, callbacks)

        is NativeSourceExecution.IntegerPolynomial -> {
            val controls = request.nonlinearInteger ?: NonlinearIntegerTheoryParams(polynomial = request.polynomial)
            val params = controls.copy(polynomial = controls.polynomial.boundTo(invocation),
                nodeBudget = controls.nodeBudget ?: request.nodeBudget)
            val numerical = native.request.numericalProjection
            if (affine != null && numerical != null) {
                return SourceExecutionResult.Linear(
                    invocation,
                    native.request.optimizeNumerically(
                        numerical, affine, invocation.maximizeSourceObjective, params, engine,
                        callbacks.onLinearIncumbent,
                    ),
                )
            }
            val objective = quadratic ?: affine?.toQuadraticObjectiveSpec()
            if (objective == null) {
                SourceExecutionResult.Polynomial(
                    invocation,
                    OpenTheoryPipeline.execute(native.request, params, engine, request.cores),
                )
            } else {
                SourceExecutionResult.Quadratic(
                    invocation,
                    OpenTheoryPipeline.minimize(
                        native.request,
                        objective,
                        params,
                        engine,
                        sense,
                        request.cores,
                        callbacks.onQuadraticIncumbent,
                    ),
                )
            }
        }

        is NativeSourceExecution.Functions -> {
            val controls = request.transcendental ?: TranscendentalTheoryParams(
                maximumWork = request.polynomial.maximumWork,
                maximumDenseCoefficients = request.polynomial.maximumDenseCoefficients,
                maximumMatrixCells = request.polynomial.maximumMatrixCells,
                timeout = request.polynomial.timeout,
                cancellation = request.polynomial.cancellation,
                strategy = request.polynomial.strategy,
            )
            val params = controls.copy(
                cancellation = controls.cancellation.withAccounting(
                    if (controls.cancellation.accounting != null) controls.cancellation else invocation.cancellation,
                ) or invocation.cancellation,
                timeout = controls.timeout or invocation.nativeDeadline(),
                nodeBudget = controls.nodeBudget ?: request.nodeBudget,
            )
            if (invocation.operation == ExecutionOperation.OPTIMIZE) {
                val validate = validation?.let { publication ->
                    { candidate: TranscendentalAssignment, stop: ExecutionControl ->
                        if (publication.accept(candidate, stop)) null else publication.reason
                    }
                }
                val result = optimizeTranscendental(
                    native.request, params, engine, callbacks.onLinearIncumbent, validate,
                )
                if (invocation.request.requiresQuadraticCompletion) {
                    SourceExecutionResult.Quadratic(invocation, result.asQuadraticExecution(
                        invocation.source.problem, requireNotNull(quadratic), sense,
                    ))
                } else {
                    SourceExecutionResult.TranscendentalOptimization(invocation, result)
                }
            } else {
                SourceExecutionResult.Transcendental(invocation,
                    OpenTheoryPipeline.execute(native.request, params, engine, request.cores))
            }
        }
    }
}

internal fun executePolynomialSource(
    request: SourceExecutionRequest,
    polynomial: PolynomialTheoryRequest,
    affine: LinearObjective?,
    quadratic: QuadraticObjectiveSpec?,
    callbacks: SourceExecutionCallbacks,
): SourceExecutionResult {
    val invocation = request.invocation
    val execution = executePolynomialRoute(
        invocation, polynomial, affine, quadratic, request.polynomial,
        request.presolveConfig, request.presolveCancellation, request.presolveBudget,
        request.cores, request.nodeBudget, callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent,
    )
    val result = when (execution) {
        is PolynomialRouteExecution.Refuted -> SourceExecutionResult.Refuted(invocation)
        is PolynomialRouteExecution.Declined -> SourceExecutionResult.Declined(invocation, execution.reason)
        is PolynomialRouteExecution.Satisfaction -> SourceExecutionResult.Polynomial(invocation, execution.execution)
        is PolynomialRouteExecution.Optimization -> SourceExecutionResult.Quadratic(invocation, execution.execution)
        is PolynomialRouteExecution.NumericalOptimization ->
            SourceExecutionResult.Linear(invocation, execution.execution)
    }
    return result.also { it.preparationStats = execution.preparationStats }
}

internal fun PreparedSourceInvocation.nativeDeadline(): ExecutionControl =
    cancellation.deadline()?.let { ExecutionControl.until(it) } ?: ExecutionControl.Never
