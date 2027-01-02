package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.sourceSense
import com.eignex.klause.solver.execution.sourceUnits
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.solver.theory.QuadraticIncumbentPublication
import com.eignex.klause.solver.theory.QuadraticOptimizationExecution
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BigFraction

// Quadratic results keep the source direction throughout, so only the working scale is removed.
internal fun QuadraticOptimizationResult.sourceAnswer(invocation: PreparedSourceInvocation): SourceAnswer {
    val unit = invocation.sourceUnits(BigFraction.ONE)
    fun value(working: AlgebraicReal): SourceValue = SourceValue.Algebraic(
        if (unit == BigFraction.ONE) working
        else AlgebraicArithmetic().let { it.multiply(working, it.rational(unit)) },
    )
    fun stated(proved: QuadraticObjectiveBound) = SourceBound(value(proved.value), proved.strict)
    fun point(incumbent: QuadraticIncumbent) = OpenTheoryAssignment.Sampled(incumbent.sample)
    return when (this) {
        is QuadraticOptimizationResult.Optimal ->
            if (gapClosed) SourceAnswer.Optimal(point(incumbent), value(incumbent.value), stated(bound))
            else SourceAnswer.Optimal(point(incumbent), value(bound.value))
        is QuadraticOptimizationResult.UnattainedLimit ->
            SourceAnswer.Limit(point(incumbent), value(incumbent.value), stated(bound))
        is QuadraticOptimizationResult.Unbounded ->
            SourceAnswer.Unbounded(point(incumbent), value(incumbent.value))
        is QuadraticOptimizationResult.BestFound ->
            SourceAnswer.Incumbent(point(incumbent), value(incumbent.value), bound?.let(::stated))
        is QuadraticOptimizationResult.Infeasible -> SourceAnswer.Infeasible
        is QuadraticOptimizationResult.Unknown -> SourceAnswer.Undecided(bound?.let(::stated))
    }
}

internal fun forwardQuadraticIncumbent(
    onLinearIncumbent: ((SourceIncumbentPublication) -> Unit)?,
    onQuadraticIncumbent: ((QuadraticIncumbentPublication) -> Unit)?,
): ((SourceIncumbentPublication) -> Unit)? = when {
    onQuadraticIncumbent == null -> onLinearIncumbent
    else -> { publication ->
        onLinearIncumbent?.invoke(publication)
        val score = (publication.value as? SourceValue.Rational)?.value
        if (score != null) {
            onQuadraticIncumbent(
                QuadraticIncumbentPublication(
                    publication.version,
                    QuadraticIncumbent(publication.sample, AlgebraicArithmetic().rational(score)),
                ),
            )
        }
    }
}

// The result of a numerical route, as a quadratic execution when the invocation asked for one.
internal fun OpenTheoryExecution.Optimize.numericalResult(
    invocation: PreparedSourceInvocation,
    answer: SourceAnswer,
    preparationStats: PresolveStats? = null,
): SourceExecutionResult {
    if (!invocation.request.requiresQuadraticCompletion) {
        return SourceExecutionResult(
            invocation, answer, NativeEvidence.Open(this), preparationStats = preparationStats,
        )
    }
    return asQuadraticExecution(invocation, answer).quadraticResult(invocation, preparationStats)
}

internal fun QuadraticOptimizationExecution.quadraticResult(
    invocation: PreparedSourceInvocation,
    preparationStats: PresolveStats? = null,
): SourceExecutionResult = SourceExecutionResult(
    invocation, result.sourceAnswer(invocation), NativeEvidence.Quadratic(this), preparationStats = preparationStats,
)

internal fun OpenTheoryExecution.Optimize.asQuadraticExecution(
    invocation: PreparedSourceInvocation,
    answer: SourceAnswer,
    workSpent: Long = 0L,
): QuadraticOptimizationExecution {
    val sense = invocation.sourceSense
    val model = ModelIdentity.of(invocation.source.problem, requireNotNull(invocation.sourceQuadraticObjective))
    val arithmetic = AlgebraicArithmetic()
    val stats = result.stats
    val reason = (result as? OpenTheoryOptimum.Bounded)?.reason ?: TerminationReason.Unsupported
    val outcome = answer.toQuadraticResult(model, arithmetic, sense, stats, reason)
    val publication = acceptedIncumbent?.let { accepted ->
        accepted.value.toAlgebraic(arithmetic)?.let { score ->
            QuadraticIncumbentPublication(accepted.version, QuadraticIncumbent(accepted.sample, score))
        }
    }
    return QuadraticOptimizationExecution(
        outcome, PolynomialTheoryStats(), 0L, workSpent, semantics = semantics,
    ).also { if (publication != null) it.retainPublication(publication) }
}

internal fun SourceValue.toAlgebraic(arithmetic: AlgebraicArithmetic): AlgebraicReal? = when (this) {
    is SourceValue.Rational -> arithmetic.rational(value)
    is SourceValue.Algebraic -> value
    is SourceValue.Extension -> null
}

private fun SourceBound.toQuadraticBound(
    model: ModelIdentity,
    arithmetic: AlgebraicArithmetic,
): QuadraticObjectiveBound? = value.toAlgebraic(arithmetic)?.let { boundValue ->
    QuadraticObjectiveBound(boundValue, strict, QuadraticCertificate.attested(model, QuadraticClaim.Bound))
}

private fun SourceAnswer.toQuadraticResult(
    model: ModelIdentity,
    arithmetic: AlgebraicArithmetic,
    sense: ObjectiveSense,
    stats: SolveStats,
    reason: TerminationReason,
): QuadraticOptimizationResult {
    fun attestation(claim: QuadraticClaim) = QuadraticCertificate.attested(model, claim)
    fun incumbent(point: OpenTheoryAssignment, value: SourceValue): QuadraticIncumbent? {
        val sample = (point as? OpenTheoryAssignment.Sampled)?.sample ?: return null
        val score = value.toAlgebraic(arithmetic) ?: return null
        return QuadraticIncumbent(sample, score)
    }
    return when (this) {
        is SourceAnswer.Optimal -> {
            val best = incumbent(point, value)
                ?: return QuadraticOptimizationResult.Unknown(null, TerminationReason.Unsupported, sense, stats)
            val bound = gapBound?.toQuadraticBound(model, arithmetic)
                ?: QuadraticObjectiveBound(best.value, false, attestation(QuadraticClaim.Bound))
            QuadraticOptimizationResult.Optimal(
                best, bound, attestation(QuadraticClaim.Optimal), sense, stats, gapClosed = gapBound != null,
            )
        }
        SourceAnswer.Infeasible -> QuadraticOptimizationResult.Infeasible(
            attestation(QuadraticClaim.Infeasible), sense, stats,
        )
        is SourceAnswer.Unbounded -> {
            val best = incumbent(point, value)
                ?: return QuadraticOptimizationResult.Unknown(null, TerminationReason.Unsupported, sense, stats)
            QuadraticOptimizationResult.Unbounded(best, attestation(QuadraticClaim.Unbounded), sense, stats)
        }
        is SourceAnswer.Incumbent -> {
            val best = incumbent(point, value)
            val provedBound = bound?.toQuadraticBound(model, arithmetic)
            if (best == null) QuadraticOptimizationResult.Unknown(provedBound, reason, sense, stats)
            else QuadraticOptimizationResult.BestFound(best, provedBound, reason, sense, stats)
        }
        is SourceAnswer.Limit -> {
            val best = incumbent(point, value)
            val provedBound = bound.toQuadraticBound(model, arithmetic)
            if (best == null || provedBound == null) {
                QuadraticOptimizationResult.Unknown(null, TerminationReason.Unsupported, sense, stats)
            } else {
                QuadraticOptimizationResult.UnattainedLimit(
                    best, provedBound, attestation(QuadraticClaim.UnattainedLimit), sense, stats,
                )
            }
        }
        else -> QuadraticOptimizationResult.Unknown(
            (this as? SourceAnswer.Undecided)?.bound?.toQuadraticBound(model, arithmetic), reason, sense, stats,
        )
    }
}
