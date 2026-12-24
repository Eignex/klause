package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.polynomialRequest
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.stats.PresolvePreparationStage
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import kotlin.time.TimeSource

internal fun PolynomialTheoryRequest.prepareSource(
    config: PresolveConfig,
    objective: LinearObjective?,
    preparationStop: ExecutionControl,
    containingStop: ExecutionControl,
    budget: PresolveBudget?,
    solutionSetSensitive: Boolean = false,
): PreparedSource = PresolvePipeline.prepareSource(
    resolvedModel().source, config, objective, solutionSetSensitive, preparationStop or containingStop,
    presolveBudget = budget,
)

internal fun PolynomialTheoryRequest.afterSourcePreparation(
    prepared: PreparedSource,
    cancellation: ExecutionControl,
): PolynomialTheoryRequest? {
    require(prepared.source === resolvedModel().source)
    val mark = TimeSource.Monotonic.markNow()
    val selected = if (prepared.changed) {
        val plan = prepared.budget.observePreparation(
            PresolvePreparationStage.SOURCE_ENCODER, PresolveLane.SOURCE, prepared.problem, cancellation,
        ) { token, observation ->
            prepared.problem.preparePolynomialExecutionPlan(
                projections = requireNotNull(preparedPlan.factorProjections).forEngineView(prepared.problem),
                cancellation = token,
            ).also { if (it.decline == PreparedPlanDecline.RESOURCE) observation.preparationInterrupted() }
        }
        if (plan.execution !is PreparedExecution.Polynomial) {
            prepared.elapsed += mark.elapsedNow()
            return null
        }
        plan.polynomialRequest()
    } else this
    prepared.components = selected.preparedPlan.factorProjections
        ?.independentLayout(cancellation, prepared.budget)?.stats
    prepared.elapsed += mark.elapsedNow()
    return PolynomialTheoryRequest(selected.problem, selected.preparedPlan, prepared, preparedPlan, gapTolerance)
}

internal fun PolynomialTheoryRequest.reconstructSource(
    incumbent: QuadraticIncumbent,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
): QuadraticIncumbent? {
    if (sourcePreparation?.changed != true) return incumbent
    return reconstructSource(incumbent.sample, params, verification)?.let { point ->
        if (point === incumbent.sample) incumbent else incumbent.copy(sample = point)
    }
}

internal fun PolynomialTheoryRequest.publishSource(
    result: QuadraticOptimizationResult,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
    accepted: ReconstructedPolynomialIncumbent? = null,
): QuadraticOptimizationResult {
    if (sourcePreparation == null) return result
    val stats = preparationStats(result.stats)
    val withPoint = result as? QuadraticOptimizationResult.WithIncumbent
    val point = withPoint?.let {
        val incumbent = it.incumbent
        if (accepted != null && accepted.reduced === incumbent.sample) {
            incumbent.copy(sample = accepted.source.incumbent.sample)
        } else reconstructSource(incumbent, params, verification)
    }
    if (withPoint != null && point == null) {
        val reason = params.sourceVerificationReason(verification)
        return QuadraticOptimizationResult.Unknown(withPoint.publicationBound(), reason, result.sense, stats)
    }
    return when (result) {
        is QuadraticOptimizationResult.Optimal -> result.copy(incumbent = requireNotNull(point), stats = stats)
        is QuadraticOptimizationResult.UnattainedLimit -> result.copy(incumbent = requireNotNull(point), stats = stats)
        is QuadraticOptimizationResult.Unbounded -> result.copy(incumbent = requireNotNull(point), stats = stats)
        is QuadraticOptimizationResult.BestFound -> result.copy(incumbent = requireNotNull(point), stats = stats)
        is QuadraticOptimizationResult.Infeasible -> result.copy(stats = stats)
        is QuadraticOptimizationResult.Unknown -> result.copy(stats = stats)
    }
}

internal class ReconstructedPolynomialIncumbent(
    val reduced: Sample,
    val source: QuadraticIncumbentPublication,
)

internal fun QuadraticOptimizationResult.WithIncumbent.publicationBound(): QuadraticObjectiveBound? = when (this) {
    is QuadraticOptimizationResult.Optimal -> bound
    is QuadraticOptimizationResult.UnattainedLimit -> bound
    is QuadraticOptimizationResult.BestFound -> bound
    is QuadraticOptimizationResult.Unbounded -> null
}

internal fun PolynomialTheoryRequest.reconstructSource(
    sample: Sample,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
): Sample? = prepareSourceReconstruction(sample, params, verification).finish().sample

internal class PolynomialSourceWitness(val sample: Sample?)

internal fun PolynomialTheoryRequest.prepareSourceReconstruction(
    sample: Sample,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
): RetainedArithmeticCursor<PolynomialSourceWitness> = RetainedArithmeticCursor { own ->
    sequence {
        val preparation = sourcePreparation?.takeIf { it.changed }
        if (preparation == null) {
            yield(PolynomialSourceWitness(sample))
            return@sequence
        }
        if (verification()) {
            yield(PolynomialSourceWitness(null))
            return@sequence
        }
        val point = preparation.mapping.reconstructFrom(preparation.problem, sample)
        yield(null)
        val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
        val checking = prepareQuadraticSourceWitness(originalPlan, point, verification, limits)
        own(checking)
        var checked = checking.next()
        while (checked == null) {
            yield(null)
            checked = checking.next()
        }
        own(null)
        yield(PolynomialSourceWitness(if (checked == SourceEvidenceCheck.Checked) point else null))
    }.iterator()
}

internal fun PolynomialTheoryParams.sourceVerificationReason(verification: ExecutionControl): TerminationReason = when {
    timeout() -> TerminationReason.Timeout
    cancellation() -> TerminationReason.Cancelled
    verification() -> TerminationReason.BudgetExhausted
    else -> TerminationReason.Unsupported
}

internal fun PolynomialTheoryRequest.preparationStats(stats: SolveStats): SolveStats {
    val preparation = sourcePreparation?.stats ?: return stats
    val elapsedMs = requireNotNull(preparation.effort).elapsed.inWholeMilliseconds
    return stats.copy(presolve = preparation, run = stats.run.copy(wallMs = stats.run.wallMs + elapsedMs))
}

internal fun SolveResult.withStats(stats: SolveStats): SolveResult = when (this) {
    is SolveResult.Sat -> copy(stats = stats)
    is SolveResult.Unsat -> copy(stats = stats)
    is SolveResult.Unknown -> copy(stats = stats)
}
