package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.VarList
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.observePreparation
import com.eignex.klause.presolve.preparationInterrupted
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.decimalValue
import com.eignex.klause.solver.validation.prepareAdjacentPublishedReals
import com.eignex.klause.solver.validation.withinOptimalityGap
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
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
    prepared.elapsed += mark.elapsedNow()
    return PolynomialTheoryRequest(selected.problem, selected.preparedPlan, prepared, preparedPlan, gapTolerance)
}

internal fun PolynomialTheoryRequest.reconstructSource(
    incumbent: QuadraticIncumbent,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
    publication: PolynomialPublicationAttempt? = null,
    recordRejection: Boolean = true,
): QuadraticIncumbent? {
    if (sourcePreparation?.changed != true && sourceTolerance == null && publication == null) return incumbent
    return reconstructSource(incumbent.sample, params, verification, publication, recordRejection)?.let { point ->
        when {
            sourceTolerance != null || publication != null -> objective.publishedIncumbent(point, verification)
            point === incumbent.sample -> incumbent
            else -> incumbent.copy(sample = point)
        }
    }
}

internal fun PolynomialTheoryRequest.publishSource(
    result: QuadraticOptimizationResult,
    objective: QuadraticObjectiveSpec,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
    publication: PolynomialPublicationAttempt? = null,
    accepted: ReconstructedPolynomialIncumbent? = null,
): QuadraticOptimizationResult {
    if (sourcePreparation == null && sourceTolerance == null && publication == null) return result
    val stats = preparationStats(result.stats)
    val withPoint = result as? QuadraticOptimizationResult.WithIncumbent
    val bound = withPoint?.publicationBound()
    val point = withPoint?.let {
        val incumbent = it.incumbent
        if (accepted != null && accepted.reduced === incumbent.sample) {
            val checked = accepted.source.incumbent
            if (sourceTolerance != null || publication != null) checked else incumbent.copy(sample = checked.sample)
        } else reconstructSource(incumbent, objective, params, verification, publication)
    }
    if (withPoint != null && point == null) {
        val reason = params.sourceVerificationReason(verification)
        if (publication?.refused == true) publication.unpublishedOptimum = withPoint
        return QuadraticOptimizationResult.Unknown(bound, reason, result.sense, stats)
    }
    if (point != null && bound != null && sourceTolerance != null) {
        val gap = publicationGap().takeIf { result is QuadraticOptimizationResult.Optimal }
        val authority = objective.publicationAuthority(bound, point, result.sense, params, verification, gap)
        val stopped = params.sourceVerificationReason(verification)
        val reason = if (stopped == TerminationReason.Unsupported) TerminationReason.RepresentationDeclined else stopped
        return requireNotNull(withPoint).withPublicationAuthority(point, authority, reason).withPortfolioStats(stats)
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

internal enum class PolynomialPublicationAuthority {
    NONE,
    BOUND,
    GAP,
    ATTAINED,
}

internal fun QuadraticOptimizationResult.WithIncumbent.withPublicationAuthority(
    point: QuadraticIncumbent,
    authority: PolynomialPublicationAuthority,
    reason: TerminationReason,
): QuadraticOptimizationResult.WithIncumbent {
    val retained = publicationBound()?.takeUnless { authority == PolynomialPublicationAuthority.NONE }
    if (retained == null || (this is QuadraticOptimizationResult.Optimal &&
            authority == PolynomialPublicationAuthority.BOUND)
    ) {
        return QuadraticOptimizationResult.BestFound(point, retained,
            (this as? QuadraticOptimizationResult.BestFound)?.reason ?: reason, sense, stats)
    }
    return when (this) {
        is QuadraticOptimizationResult.Optimal -> if (authority == PolynomialPublicationAuthority.GAP) {
            copy(incumbent = point, certificate = retained.certificate, evidence = null, gapClosed = true)
        } else copy(incumbent = point)
        is QuadraticOptimizationResult.UnattainedLimit -> copy(incumbent = point)
        is QuadraticOptimizationResult.BestFound -> copy(incumbent = point)
        is QuadraticOptimizationResult.Unbounded -> copy(incumbent = point)
    }
}

// The original policy can admit rounded values beyond an objective bound proved on the uniform band.
internal fun QuadraticObjectiveSpec.publicationAuthority(
    bound: QuadraticObjectiveBound,
    point: QuadraticIncumbent,
    sense: ObjectiveSense,
    params: PolynomialTheoryParams,
    control: ExecutionControl,
    gap: OptimalityTolerance?,
): PolynomialPublicationAuthority {
    fun admissible(order: Int) = (order == 0 && !bound.strict) ||
        (if (sense == ObjectiveSense.MINIMIZE) order > 0 else order < 0)

    val binaryOrder = bound.comparePublished(point.value, params, control)
        ?: return PolynomialPublicationAuthority.NONE
    if (!admissible(binaryOrder)) return PolynomialPublicationAuthority.NONE
    val decimal = publishedObjective(point.sample, control, decimal = true, needsScale = gap?.isExact == false)
        ?: return PolynomialPublicationAuthority.NONE
    val decimalOrder = if (decimal.value == point.value.rational) binaryOrder else {
        bound.comparePublished(rationalScalar(decimal.value), params, control)
            ?: return PolynomialPublicationAuthority.NONE
    }
    if (!admissible(decimalOrder)) return PolynomialPublicationAuthority.NONE
    if (binaryOrder == 0 && decimalOrder == 0) return PolynomialPublicationAuthority.ATTAINED
    if (gap == null || gap.isExact) return PolynomialPublicationAuthority.BOUND

    fun withinGap(reading: PublishedObjective): Boolean =
        withinOptimalityGap(gap, reading.value, bound.value.lowerBound, reading.scale) &&
            withinOptimalityGap(gap, reading.value, bound.value.upperBound, reading.scale)

    if (!withinGap(decimal)) return PolynomialPublicationAuthority.BOUND
    val binary = publishedObjective(point.sample, control, needsScale = true)
        ?: return PolynomialPublicationAuthority.BOUND
    return if (withinGap(binary)) PolynomialPublicationAuthority.GAP else PolynomialPublicationAuthority.BOUND
}

private fun QuadraticObjectiveBound.comparePublished(
    objective: AlgebraicReal,
    params: PolynomialTheoryParams,
    control: ExecutionControl,
): Int? {
    return when {
        objective.upperBound < value.lowerBound -> -1
        objective.lowerBound > value.upperBound -> 1
        value.rational != null && objective.rational != null -> {
            requireNotNull(objective.rational).compareTo(requireNotNull(value.rational))
        }
        else -> {
            if (control()) return null
            val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
            try {
                AlgebraicArithmetic(PolynomialArithmetic(control, limits)).compare(objective, value)
            } catch (_: PolynomialInterrupted) {
                null
            } catch (_: PolynomialResourceLimit) {
                null
            }
        }
    }
}

internal fun PolynomialTheoryRequest.reconstructSource(
    sample: Sample,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
    publication: PolynomialPublicationAttempt? = null,
    recordRejection: Boolean = true,
): Sample? = prepareSourceReconstruction(sample, params, verification, publication, recordRejection).finish().sample

internal class PolynomialSourceWitness(val sample: Sample?)

internal fun PolynomialTheoryRequest.prepareSourceReconstruction(
    sample: Sample,
    params: PolynomialTheoryParams,
    verification: ExecutionControl,
    publication: PolynomialPublicationAttempt? = null,
    recordRejection: Boolean = true,
): RetainedArithmeticCursor<PolynomialSourceWitness> = RetainedArithmeticCursor { own ->
    sequence {
        val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
        val preparation = sourcePreparation?.takeIf { it.changed }
        val lifted = if (preparation == null) sample else {
            if (verification()) {
                yield(PolynomialSourceWitness(null))
                return@sequence
            }
            val point = preparation.mapping.reconstructFrom(preparation.problem, sample)
            yield(null)
            val checking = prepareQuadraticSourceWitness(originalPlan, point, verification, limits)
            own(checking)
            val checked = try {
                var result = checking.next()
                while (result == null) {
                    yield(null)
                    result = checking.next()
                }
                result
            } finally {
                own(null)
            }
            if (checked != SourceEvidenceCheck.Checked) {
                yield(PolynomialSourceWitness(null))
                return@sequence
            }
            point
        }
        val widening = sourceTolerance
        val tolerance = publication?.tolerance ?: widening
        if (tolerance == null) {
            yield(PolynomialSourceWitness(lifted))
            return@sequence
        }
        val narrowing = lifted.preparePublishedFloats(verification, limits)
        var narrowedPoint = narrowing.next()
        while (narrowedPoint == null) {
            yield(null)
            narrowedPoint = narrowing.next()
        }
        val published = narrowedPoint.sample
        if (published == null || verification()) {
            yield(PolynomialSourceWitness(null))
            return@sequence
        }
        var rejected: VarList? = null
        val adjusted = if (tolerance.acceptsPublished(published, verification) { rejected = it }) null else {
            val checking = verification.includingStop(publicationNarrowing())
            val candidates = prepareAdjacentPublishedReals(published.reals, checking) { reals ->
                tolerance.acceptsPublished(published.copy(reals = reals), checking, null)
            }
            var candidate = candidates.next()
            while (candidate == null) {
                yield(null)
                candidate = candidates.next()
            }
            val values = candidate.values
            if (values == null) {
                if (recordRejection && !verification()) rejected?.let { publication?.reject(published, it, verification) }
                yield(PolynomialSourceWitness(null))
                return@sequence
            }
            values
        }
        val narrowed = published.algebraicReals
        val point = when {
            widening != null -> published
            narrowed != null && lifted.exactReals == null -> lifted.withNarrowedReals(published.reals, narrowed)
            else -> lifted
        }
        yield(PolynomialSourceWitness(if (adjusted == null) point else point.withPublishedReals(adjusted)))
    }.iterator()
}

private class PublishedObjective(val value: BigFraction, val scale: BigFraction)

private fun QuadraticObjectiveSpec.publishedObjective(
    point: Sample,
    control: ExecutionControl,
    decimal: Boolean = false,
    needsScale: Boolean = false,
): PublishedObjective? {
    fun value(variable: QuadraticVariable): BigFraction = when (variable) {
        is QuadraticVariable.Bool -> if (point.boolValue(variable.id.index)) BigFraction.ONE else BigFraction.ZERO
        is QuadraticVariable.Int -> BigFraction.of(point.exactIntValue(variable.id.index), BIG_ONE)
        is QuadraticVariable.Real -> {
            val id = variable.id.index
            val coordinate = point.publishedRealValue(id) ?: point.approximateRealValue(id)
            if (decimal) decimalValue(coordinate) else requireNotNull(BigFraction.ofDouble(coordinate))
        }
    }
    var total = BigFraction.of(constant.numerator, constant.denominator)
    var scale = BigFraction.ZERO
    for (term in terms) {
        control.charge(1)
        if (control()) return null
        val product = term.second?.let { value(term.first) * value(it) } ?: value(term.first)
        val weighted = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator) * product
        total += weighted
        if (needsScale) scale = if (weighted.signum() < 0) scale - weighted else scale + weighted
    }
    return if (control()) null else PublishedObjective(total, scale)
}

internal fun QuadraticObjectiveSpec.publishedIncumbent(
    point: Sample,
    control: ExecutionControl,
): QuadraticIncumbent? = publishedObjective(point, control)?.let { QuadraticIncumbent(point, rationalScalar(it.value)) }

internal fun PolynomialTheoryRequest.publicationGap(): OptimalityTolerance {
    val semantics = resolvedModel().source.semantics.effective
    return semantics.optimalityTolerance ?: semantics.feasibilityTolerance?.let {
        // Relative feasibility slack can use a value outside the domain of an optimality gap.
        val relative = it.relative.takeIf { value -> value < SemanticRational.ONE } ?: SemanticRational.ZERO
        OptimalityTolerance(it.absolute, relative)
    } ?: OptimalityTolerance()
}

private fun rationalScalar(value: BigFraction): AlgebraicReal =
    AlgebraicReal(RationalPolynomial(listOf(value.negated(), BigFraction.ONE)), 1, RationalInterval(value, value))

// The slack the source's polynomial encoding states, or null when the theory decides the exact source.
internal val PolynomialTheoryRequest.sourceTolerance: PolynomialTolerance?
    get() = originalPlan.execution.polynomial?.completion?.tolerance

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
