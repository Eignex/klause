package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceWitnessPublication
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.pipeline.integer.executeNonlinearIntegerWithBlocks
import com.eignex.klause.solver.pipeline.integer.minimize
import com.eignex.klause.solver.pipeline.integer.optimizeNumerically
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.checkIndependentComponents
import com.eignex.klause.solver.pipeline.polynomial.PolynomialRouteExecution
import com.eignex.klause.solver.pipeline.polynomial.boundTo
import com.eignex.klause.solver.pipeline.polynomial.executePolynomialRoute
import com.eignex.klause.solver.pipeline.polynomial.executePolynomialWithBlocks
import com.eignex.klause.solver.pipeline.transcendental.asQuadraticExecution
import com.eignex.klause.solver.pipeline.transcendental.execute
import com.eignex.klause.solver.pipeline.transcendental.optimizeTranscendental
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.numericalProjection
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

internal fun executeDeclinedSource(
    request: SourceExecutionRequest,
    route: SourceProblemRoute.Declined,
): SourceExecutionResult {
    val invocation = request.invocation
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
    val reason = if (invocation.nativeDeadline()()) TerminationReason.Timeout else route.reason
    return SourceExecutionResult.Declined(invocation, reason)
}

private fun PreparedSourceInvocation.declineBeforeExecution(
    plan: PreparedSourcePlan,
): SourceExecutionResult.Declined? {
    plan.decline?.let { decline ->
        return SourceExecutionResult.Declined(
            this,
            when {
                nativeDeadline()() -> TerminationReason.Timeout
                cancellation() -> TerminationReason.Cancelled
                decline == PreparedPlanDecline.RESOURCE -> TerminationReason.BudgetExhausted
                else -> TerminationReason.Unsupported
            },
        )
    }
    return if (arithmetic == SourceArithmetic.UNSUPPORTED) {
        SourceExecutionResult.Declined(this, TerminationReason.Unsupported)
    } else {
        null
    }
}

private val PreparedSourceInvocation.sourceSense: ObjectiveSense
    get() = if (maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE

internal fun executeIntegerPolynomialSource(
    request: SourceExecutionRequest,
    route: SourceProblemRoute.IntegerPolynomial,
    callbacks: SourceExecutionCallbacks,
): SourceExecutionResult {
    val invocation = request.invocation
    invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
    val engine = invocation.request.engine
    val affine = invocation.sourceObjective
    val controls = request.nonlinearInteger ?: NonlinearIntegerTheoryParams(polynomial = request.polynomial)
    val params = controls.copy(polynomial = controls.polynomial.boundTo(invocation),
        nodeBudget = controls.nodeBudget ?: request.nodeBudget)
    if (affine != null && invocation.arithmetic == SourceArithmetic.NUMERICAL) {
        return SourceExecutionResult.Linear(
            invocation,
            route.request.optimizeNumerically(
                requireNotNull(route.request.numericalProjection), affine,
                invocation.maximizeSourceObjective, params, engine, callbacks.onLinearIncumbent,
            ),
        )
    }
    val objective = invocation.sourceQuadraticObjective ?: affine?.toQuadraticObjectiveSpec()
    return if (objective == null) {
        SourceExecutionResult.Polynomial(
            invocation,
            executeNonlinearIntegerWithBlocks(
                route.request, params, engine, request.cores, invocation.arithmetic,
            ),
        )
    } else {
        SourceExecutionResult.Quadratic(
            invocation,
            OpenTheoryPipeline.minimize(
                route.request,
                objective,
                params,
                engine,
                invocation.sourceSense,
                request.cores,
                callbacks.onQuadraticIncumbent,
            ),
        )
    }
}

internal fun executeFunctionSource(
    request: SourceExecutionRequest,
    route: SourceProblemRoute.Functions,
    callbacks: SourceExecutionCallbacks,
    validation: SourceWitnessPublication?,
): SourceExecutionResult {
    val invocation = request.invocation
    invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
    val engine = invocation.request.engine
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
    if (invocation.operation != ExecutionOperation.OPTIMIZE) {
        return SourceExecutionResult.Transcendental(invocation,
            OpenTheoryPipeline.execute(route.request, params, engine, request.cores))
    }
    val validate = validation?.let { publication ->
        { candidate: TranscendentalAssignment, stop: ExecutionControl ->
            if (publication.accept(candidate, stop)) null else publication.reason
        }
    }
    val result = optimizeTranscendental(route.request, params, engine, callbacks.onLinearIncumbent, validate)
    return if (invocation.request.requiresQuadraticCompletion) {
        SourceExecutionResult.Quadratic(invocation, result.asQuadraticExecution(
            invocation.source.problem, requireNotNull(invocation.sourceQuadraticObjective), invocation.sourceSense,
        ))
    } else {
        SourceExecutionResult.TranscendentalOptimization(invocation, result)
    }
}

internal fun executePolynomialSource(
    request: SourceExecutionRequest,
    route: SourceProblemRoute.Polynomial,
    callbacks: SourceExecutionCallbacks,
): SourceExecutionResult {
    val invocation = request.invocation
    invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
    val linearSource = invocation.linearSource
    val polynomial = if (linearSource == null) {
        route.request
    } else {
        PolynomialTheoryRequest(
            route.request.problem,
            route.preparedPlan.linearWorkingPlan(),
            gapTolerance = linearSource.workingGapTolerance(),
        )
    }
    val execution = executePolynomialRoute(
        invocation, polynomial, invocation.workingLinearObjective, invocation.sourceQuadraticObjective,
        request.polynomial, request.presolveConfig, request.presolveCancellation, request.presolveBudget,
        request.cores, request.nodeBudget, callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent,
        ::executePolynomialWithBlocks,
    )
    val result = when (execution) {
        is PolynomialRouteExecution.Refuted -> SourceExecutionResult.Refuted(invocation)
        is PolynomialRouteExecution.Declined -> SourceExecutionResult.Declined(invocation, execution.reason)
        is PolynomialRouteExecution.Satisfaction -> SourceExecutionResult.Polynomial(invocation, execution.execution)
        is PolynomialRouteExecution.Optimization -> SourceExecutionResult.Quadratic(invocation, execution.execution)
        is PolynomialRouteExecution.NumericalOptimization ->
            SourceExecutionResult.Linear(invocation, execution.execution)
    }
    return result.also {
        it.preparationStats = if (it is SourceExecutionResult.Polynomial) {
            it.result.result.stats.presolve ?: execution.preparationStats
        } else {
            execution.preparationStats
        }
    }
}

internal fun PreparedSourceInvocation.nativeDeadline(): ExecutionControl =
    cancellation.deadline()?.let { ExecutionControl.until(it) } ?: ExecutionControl.Never
