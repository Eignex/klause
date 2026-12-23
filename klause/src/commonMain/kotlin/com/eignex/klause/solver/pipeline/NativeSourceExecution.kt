package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.presolve.OpenPresolveResult
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.result.LpStats
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.withPreparationStop
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

internal fun prepareFactorQuadratic(
    request: SourceSetupRequest,
    projections: PreparedFactorProjections,
    polynomialStop: ExecutionControl,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
): SourceProblemRoute {
    val source = request.source.problem
    val boundsStop = request.boundCancellation.withPreparationStop(stop)
    val bounded = when (val result = source.probeSourceBounds(boundsStop, onLpStats)) {
        // A typed quadratic result requires its producing engine's completion certificate.
        OpenPresolveResult.Refuted -> if (request.requiresQuadraticCompletion) {
            source
        } else {
            return SourceProblemRoute.Refuted
        }

        is OpenPresolveResult.Tightened -> result.spec
    }
    if (stop()) return SourceProblemRoute.NativeFormula(null)
    val plan = request.boundCancellation.presolveBudget().observePreparation(
        PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.SOURCE, bounded, polynomialStop,
    ) { token, observation ->
        bounded.preparePolynomialExecutionPlan(
            original = source,
            providers = request.providers,
            projections = projections.forEngineView(bounded),
            cancellation = token,
        ).also { if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted() }
    }.let { prepared ->
        request.quadraticObjective?.let {
            prepared.withObjective(it, if (request.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE)
        } ?: prepared.withObjective(requireNotNull(request.objective), request.maximize)
    }
    if (stop()) return SourceProblemRoute.NativeFormula(null)
    val native = when (val execution = plan.execution) {
        is PreparedExecution.Polynomial -> NativeSourceExecution.Polynomial(plan.polynomialRequest())

        is PreparedExecution.NonlinearInteger -> NativeSourceExecution.IntegerPolynomial(
            NonlinearIntegerTheoryRequest(execution.source, plan),
        )

        else -> null
    }
    if (native == null) {
        return SourceProblemRoute.NativeFormula(
            null,
            if (plan.decline == PreparedPlanDecline.RESOURCE) {
                TerminationReason.BudgetExhausted
            } else {
                TerminationReason.Unsupported
            },
        )
    }
    return SourceProblemRoute.NativeFormula(native)
}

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
        is NativeSourceExecution.Polynomial -> {
            val params = request.polynomial.nativeBoundTo(invocation)
            val source = if (invocation.canonicalPolynomial) {
                val model = native.request.resolvedModel().source
                val protection = if (quadratic == null) {
                    affine?.let { if (invocation.maximizeSourceObjective) it.negated() else it }
                } else {
                    // A nonlinear objective has no coefficient sign for dual fixing.
                    LinearObjective(boolWeights = LongArray(model.numBoolVars) { 1L },
                        intCoefficients = LongArray(model.numIntVars) { 1L })
                }
                native.request.prepareSource(request.presolveConfig ?: PresolveConfig.DEFAULT, protection,
                    request.presolveCancellation, params.cancellation or params.timeout, request.presolveBudget,
                    solutionSetSensitive = quadratic != null)
            } else null
            if (source?.infeasible == true) return SourceExecutionResult.Refuted(invocation).also {
                it.preparationStats = source.stats
            }
            val prepared = if (source == null) native.request else {
                native.request.afterSourcePreparation(source, params.cancellation or params.timeout)
                    ?: return SourceExecutionResult.Declined(invocation, TerminationReason.BudgetExhausted).also {
                        it.preparationStats = source.stats
                    }
            }
            val result = when {
                quadratic != null -> SourceExecutionResult.Quadratic(
                    invocation,
                    OpenTheoryPipeline.minimize(
                        prepared,
                        quadratic,
                        params,
                        engine,
                        sense,
                        request.cores,
                        callbacks.onQuadraticIncumbent,
                    ),
                )

                affine != null -> SourceExecutionResult.Quadratic(
                    invocation,
                    OpenTheoryPipeline.optimize(
                        prepared,
                        affine,
                        params,
                        engine,
                        sense,
                        request.cores,
                        callbacks.onQuadraticIncumbent,
                    ),
                )

                else -> SourceExecutionResult.Polynomial(
                    invocation,
                    OpenTheoryPipeline.execute(prepared, params, engine, request.cores),
                )
            }
            result.also { it.preparationStats = source?.stats }
        }

        is NativeSourceExecution.IntegerPolynomial -> {
            val controls = request.nonlinearInteger ?: NonlinearIntegerTheoryParams(polynomial = request.polynomial)
            val params = controls.copy(polynomial = controls.polynomial.nativeBoundTo(invocation),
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

private fun PolynomialTheoryParams.nativeBoundTo(invocation: PreparedSourceInvocation): PolynomialTheoryParams = copy(
    cancellation = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else invocation.cancellation,
    ) or invocation.cancellation,
    timeout = timeout or invocation.nativeDeadline(),
)

internal fun PreparedSourceInvocation.nativeDeadline(): ExecutionControl =
    cancellation.deadline()?.let { ExecutionControl.until(it) } ?: ExecutionControl.Never
