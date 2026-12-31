package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SourceAnalyticFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.DerivedSourceArm
import com.eignex.klause.solver.execution.containingCancellation
import com.eignex.klause.solver.execution.placesOf
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.containingDeadline
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop

internal sealed class PolynomialRouteExecution(val preparationStats: PresolveStats?) {
    class Refuted(preparationStats: PresolveStats) : PolynomialRouteExecution(preparationStats)

    class Declined(val reason: TerminationReason, preparationStats: PresolveStats?) :
        PolynomialRouteExecution(preparationStats)

    class Satisfaction(val execution: PolynomialTheoryExecution, preparationStats: PresolveStats?) :
        PolynomialRouteExecution(preparationStats)

    class Optimization(val execution: QuadraticOptimizationExecution, preparationStats: PresolveStats?) :
        PolynomialRouteExecution(preparationStats)

    class NumericalOptimization(
        val execution: OpenTheoryExecution.Optimize,
        preparationStats: PresolveStats? = null,
    ) : PolynomialRouteExecution(preparationStats)
}

internal fun executePolynomialRoute(
    invocation: PreparedSourceInvocation,
    original: PolynomialTheoryRequest,
    affine: LinearObjective?,
    quadratic: QuadraticObjectiveSpec?,
    controls: PolynomialTheoryParams,
    presolveConfig: PresolveConfig?,
    presolveCancellation: ExecutionControl,
    presolveBudget: PresolveBudget?,
    cores: Int,
    nodeBudget: NodeBudget?,
    onLinearIncumbent: ((SourceIncumbentPublication) -> Unit)?,
    onQuadraticIncumbent: ((QuadraticIncumbentPublication) -> Unit)?,
    tuning: EngineTuning,
    sourceArms: List<SourceSolveArm> = emptyList(),
): PolynomialRouteExecution {
    val params = controls.boundTo(invocation)
    val model = original.resolvedModel().source
    val engine = invocation.request.engine
    val hasAssumptions = params.strategy.hasExecutionAssumptions(engine)
    if (invocation.arithmetic == SourceArithmetic.NUMERICAL) {
        val objective = invocation.workingLinearObjective
        if (invocation.operation == ExecutionOperation.OPTIMIZE && objective == null) {
            return PolynomialRouteExecution.Declined(TerminationReason.Unsupported, null)
        }
        val prepared = if (!hasAssumptions) {
            val exactProtection = objective?.let { if (invocation.maximizeSourceObjective) it.negatedOrNull() else it }
            val protection = exactProtection ?: objective?.let {
                LinearObjective(
                    boolWeights = LongArray(model.numBoolVars) { 1L },
                    intCoefficients = LongArray(model.numIntVars) { 1L },
                    realCoefficients = it.realCoefficientValues,
                )
            }
            original.prepareSource(
                (presolveConfig ?: PresolveConfig.DEFAULT).withMatrixLanes(cores),
                protection,
                presolveCancellation.includingStop(params.cancellation).includingStop(params.timeout),
                invocation.cancellation.includingStop(params.cancellation).includingStop(params.timeout),
                presolveBudget,
                solutionSetSensitive = hasHiddenDiscreteQuadraticOperands(invocation.linearSource) ||
                    (objective != null && exactProtection == null),
            )
        } else {
            PreparedSource.unchanged(model, presolveBudget)
        }
        if (prepared.infeasible) {
            return if (engine.isWitnessOnly) {
                PolynomialRouteExecution.Declined(TerminationReason.BudgetExhausted, prepared.stats)
            } else {
                PolynomialRouteExecution.Refuted(prepared.stats)
            }
        }
        val onAccepted = forwardQuadraticIncumbent(onLinearIncumbent, onQuadraticIncumbent)
        val numerical = executeNumericalPolynomial(
            invocation, original, prepared, params, cores, nodeBudget, onAccepted, tuning,
        )
        val stats = prepared.stats
        return when (numerical) {
            NumericalPolynomialResult.Unsupported ->
                PolynomialRouteExecution.Declined(TerminationReason.Unsupported, stats)
            is NumericalPolynomialResult.Satisfaction ->
                PolynomialRouteExecution.Satisfaction(numerical.execution, stats)
            is NumericalPolynomialResult.Optimization ->
                PolynomialRouteExecution.NumericalOptimization(numerical.execution, stats)
        }
    }
    val source = if (invocation.canonicalPolynomial && !hasAssumptions) {
        val exactProtection = if (quadratic == null) {
            affine?.let { if (invocation.maximizeSourceObjective) it.negatedOrNull() else it }
        } else {
            null
        }
        val protection = when {
            exactProtection != null -> exactProtection
            quadratic != null || affine != null -> LinearObjective(
                boolWeights = LongArray(model.numBoolVars) { 1L },
                intCoefficients = LongArray(model.numIntVars) { 1L },
                realCoefficients = affine?.realCoefficientValues ?: DoubleArray(0),
            )
            else -> null
        }
        original.prepareSource(
            (presolveConfig ?: PresolveConfig.DEFAULT).withMatrixLanes(cores),
            protection,
            presolveCancellation.includingStop(params.cancellation).includingStop(params.timeout),
            invocation.cancellation.includingStop(params.cancellation).includingStop(params.timeout),
            presolveBudget,
            solutionSetSensitive = quadratic != null || (affine != null && exactProtection == null),
        )
    } else null
    if (source?.infeasible == true) return PolynomialRouteExecution.Refuted(source.stats)
    val prepared = if (source == null) original else {
        original.afterSourcePreparation(source, params.cancellation.includingStop(params.timeout))
            ?: return PolynomialRouteExecution.Declined(TerminationReason.BudgetExhausted, source.stats)
    }
    val arms = if (source == null) sourceArms else sourceArms.beside(source, params)
    val sense = if (invocation.maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
    val optimization = when {
        quadratic != null -> OpenTheoryPipeline.minimize(
            prepared, quadratic, params, engine, sense, cores, onQuadraticIncumbent,
            tuning, arms,
        )
        affine != null -> OpenTheoryPipeline.optimize(
            prepared, affine, params, engine, sense, cores, onQuadraticIncumbent,
            tuning, arms,
        )
        else -> return PolynomialRouteExecution.Satisfaction(
            executePolynomialWithBlocks(
                prepared, params, engine, cores, tuning, arms,
            ),
            source?.stats,
        )
    }
    return PolynomialRouteExecution.Optimization(optimization, source?.stats)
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
