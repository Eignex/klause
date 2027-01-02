package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.SourceAnalyticFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.DerivedSourceArm
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceRouteRun
import com.eignex.klause.solver.execution.containingCancellation
import com.eignex.klause.solver.execution.declineBeforeExecution
import com.eignex.klause.solver.execution.declined
import com.eignex.klause.solver.execution.placesOf
import com.eignex.klause.solver.execution.refuted
import com.eignex.klause.solver.execution.routeWork
import com.eignex.klause.solver.execution.sourceAnswer
import com.eignex.klause.solver.execution.sourceSense
import com.eignex.klause.solver.execution.sourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.sourceAnswer
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.linearWorkingPlan
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.containingDeadline
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl

internal fun SourceRouteRun.executePolynomialRoute(route: SourceProblemRoute.Polynomial): SourceExecutionResult {
    onScope?.invoke(ExecutionControl.Never, request.polynomial.strategy.hasNoAssumptions)
    invocation.declineBeforeExecution(route.preparedPlan)?.let { return it }
    val linearSource = invocation.linearSource
    val original = if (linearSource == null) {
        route.request
    } else {
        PolynomialTheoryRequest(
            route.request.problemOrNull,
            route.preparedPlan.linearWorkingPlan(),
            gapTolerance = linearSource.workingGapTolerance(),
        )
    }
    val affine = invocation.workingLinearObjective
    val quadratic = invocation.sourceQuadraticObjective
    val sourceArms = exactSourceArms(request.polynomial.strategy)
    val params = request.polynomial.boundTo(invocation)
    val model = original.resolvedModel().source
    val engine = invocation.request.engine
    val hasAssumptions = params.strategy.hasExecutionAssumptions(engine)
    val numerical = invocation.arithmetic == SourceArithmetic.NUMERICAL
    if (numerical && invocation.operation == ExecutionOperation.OPTIMIZE && affine == null) {
        return invocation.declined(TerminationReason.Unsupported)
    }
    val source = if (!hasAssumptions && (numerical || invocation.canonicalPolynomial)) {
        val quadraticObjective = !numerical && quadratic != null
        val exactProtection = if (quadraticObjective) null else
            affine?.let { if (invocation.maximizeSourceObjective) it.negatedOrNull() else it }
        val protection = when {
            exactProtection != null -> exactProtection
            quadraticObjective || affine != null -> LinearObjective(
                boolWeights = LongArray(model.numBoolVars) { 1L },
                intCoefficients = LongArray(model.numIntVars) { 1L },
                realCoefficients = affine?.realCoefficientValues ?: DoubleArray(0),
            )
            else -> null
        }
        original.prepareSource(
            (request.presolveConfig ?: PresolveConfig.DEFAULT).withTuning(request.tuning.presolve),
            protection,
            request.presolveCancellation.includingStop(params.cancellation).includingStop(params.timeout),
            invocation.cancellation.includingStop(params.cancellation).includingStop(params.timeout),
            request.presolveBudget,
            solutionSetSensitive = quadraticObjective || (affine != null && exactProtection == null) ||
                (numerical && hasHiddenDiscreteQuadraticOperands(linearSource)),
        )
    } else null
    if (source?.infeasible == true) {
        return if (numerical && engine.isWitnessOnly) {
            invocation.declined(TerminationReason.BudgetExhausted, source.stats)
        } else {
            invocation.refuted(source.stats)
        }
    }
    if (numerical) {
        val prepared = source ?: PreparedSource.unchanged(model, request.presolveBudget)
        val onAccepted = forwardQuadraticIncumbent(callbacks.onLinearIncumbent, callbacks.onQuadraticIncumbent)
        val result = executeNumericalPolynomial(
            invocation, original, prepared, params, request.cores, request.nodeBudget, onAccepted, request.tuning,
        )
        return when (result) {
            NumericalPolynomialResult.Unsupported -> invocation.declined(TerminationReason.Unsupported, prepared.stats)
            is NumericalPolynomialResult.Satisfaction -> result.execution.satisfaction(invocation, prepared.stats)
            is NumericalPolynomialResult.Optimization -> result.execution.numericalResult(
                invocation, result.execution.numericalAnswer(invocation), prepared.stats,
            )
        }
    }
    val prepared = if (source == null) original else {
        original.afterSourcePreparation(source, params.cancellation.includingStop(params.timeout))
            ?: return invocation.declined(TerminationReason.BudgetExhausted, source.stats)
    }
    val arms = if (source == null) sourceArms else sourceArms.beside(source, params)
    val optimization = when {
        quadratic != null -> OpenTheoryPipeline.minimize(
            prepared, quadratic, params, engine, invocation.sourceSense, request.cores, callbacks.onQuadraticIncumbent,
            request.tuning, arms,
        )
        affine != null -> OpenTheoryPipeline.optimize(
            prepared, affine, params, engine, invocation.sourceSense, request.cores, callbacks.onQuadraticIncumbent,
            request.tuning, arms,
        )
        else -> return executePolynomialWithBlocks(
            prepared, params, engine, request.cores, request.tuning, arms,
        ).satisfaction(invocation, source?.stats)
    }
    return optimization.quadraticResult(invocation, source?.stats)
}

private fun PolynomialTheoryExecution.satisfaction(
    invocation: PreparedSourceInvocation,
    observed: PresolveStats?,
): SourceExecutionResult = SourceExecutionResult(
    invocation, result.sourceAnswer(), NativeEvidence.Open(OpenTheoryExecution.Satisfy(result)), routeWork,
    result.stats.presolve ?: observed,
)

// The numerical search states a ray's base value in the source's own direction, and an optimum without a rational value
// as a bounded point beside the bound that closed its gap.
private fun OpenTheoryExecution.Optimize.numericalAnswer(invocation: PreparedSourceInvocation): SourceAnswer {
    (result as? OpenTheoryOptimum.Unbounded)?.let {
        return SourceAnswer.Unbounded(it.witness, SourceValue.Rational(it.value))
    }
    val answer = sourceAnswer(invocation)
    val bound = evidence.nonrationalGapBound
    if (bound == null || answer !is SourceAnswer.Incumbent) return answer
    return SourceAnswer.Optimal(answer.point, answer.value, SourceBound(invocation.sourceValue(bound), strict = false))
}

// These arms beside the problem that [prepared] derives from their source.
private fun List<SourceSolveArm>.beside(
    prepared: PreparedSource,
    params: PolynomialTheoryParams,
): List<SourceSolveArm> {
    if (!prepared.changed) return this
    val stop = params.cancellation.includingStop(params.timeout)
    return map { arm ->
        DerivedSourceArm(arm, prepared.source) {
            prepared.mapping.retainedCoordinates(stop)?.placesOf(prepared.source)
        }
    }
}

internal fun PolynomialTheoryParams.boundTo(invocation: PreparedSourceInvocation): PolynomialTheoryParams = copy(
    cancellation = invocation.containingCancellation(cancellation),
    timeout = timeout.includingStop(invocation.containingDeadline(timeout)),
)

private fun PolynomialStrategyParams.hasExecutionAssumptions(engine: FiniteEngine): Boolean {
    val backtrackAssumptions = backtrack.withAssumptions(assumptions).assumptions
    val lsAssumptions = localSearch.withAssumptions(assumptions).assumptions
    return !backtrackAssumptions.isEmpty || !backtrackAssumptions.deductions.isEmpty ||
        ((engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS || engine == FiniteEngine.MIXED) &&
            (!lsAssumptions.isEmpty || !lsAssumptions.deductions.isEmpty))
}

private fun hasHiddenDiscreteQuadraticOperands(source: PreparedLinearSource?): Boolean {
    val quadratic = source?.quadratic ?: return false
    val columns = source.view.columns
    fun isDiscrete(column: Int): Boolean = column in columns.indices && !Term.isReal(columns[column])
    return quadratic.functions.any { fn ->
        isDiscrete(fn.result) || isDiscrete(fn.expected) || when (fn) {
            is SourceAnalyticFunction -> isDiscrete(fn.input)
            is SourceEuclideanNorm -> fn.inputs.any(::isDiscrete)
            is SourcePolynomialFunction -> fn.input?.let(::isDiscrete) == true
        }
    }
}
