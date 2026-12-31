package com.eignex.klause.count

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
sealed interface LeafCandidateDecision {
    @InternalKlauseApi
    class Witness(val sample: Sample) : LeafCandidateDecision

    @InternalKlauseApi
    data object Refuted : LeafCandidateDecision

    @InternalKlauseApi
    data object Undecided : LeafCandidateDecision
}

@InternalKlauseApi
fun interface LeafCandidateCompleter {
    fun complete(candidate: Sample, cancellation: ExecutionControl): LeafCandidateDecision
}

@InternalKlauseApi
interface CountingRunner {
    fun approximate(config: ApproxCountConfig): Count

    fun approximate(config: ApproxCountConfig, assumptions: Assumptions): Count

    fun exact(config: ExactCountConfig): Sequence<Count>

    fun exact(config: ExactCountConfig, assumptions: Assumptions): Sequence<Count>

    fun count(config: CountConfig, assumptions: Assumptions): Count

    fun accurateSamples(assumptions: Assumptions, config: SamplingConfig): Sequence<Sample>
}

@InternalKlauseApi
fun interface CountingSupport {
    fun open(problem: BakedProblem, completer: LeafCandidateCompleter?): CountingRunner
}

@InternalKlauseApi
fun SamplingConfig.withEffectiveCancellation(other: ExecutionControl): SamplingConfig {
    val combined = when {
        other === ExecutionControl.Never -> cancellation
        cancellation === ExecutionControl.Never -> other
        cancellation.accounting == null && other.accounting != null -> other.includingStop(cancellation)
        else -> cancellation.includingStop(other)
    }
    return if (combined === cancellation) this else copy(cancellation = combined)
}

@InternalKlauseApi
fun combineCounts(
    proven: Count,
    cancellation: ExecutionControl = ExecutionControl.Never,
    approximate: () -> Count,
): Count {
    if (proven.exact || cancellation()) return proven
    val approx = approximate()
    val provenPolicy = proven.semantics
    val approximatePolicy = approx.semantics
    if (provenPolicy != null && approximatePolicy != null) {
        require(
            provenPolicy.declared == approximatePolicy.declared &&
                provenPolicy.effective == approximatePolicy.effective,
        ) { "count bounds belong to different source interpretations" }
    }
    val semantics = provenPolicy?.takeIf { approximatePolicy != null }
    val lower = maxOf(proven.lower, approx.lower)
    val upper = maxOf(lower, minOf(proven.upper, approx.upper))
    return Count(
        estimate = approx.estimate.coerceIn(lower, upper),
        lower = lower,
        upper = upper,
        exact = approx.exact,
        confidence = approx.confidence,
        semantics = semantics,
    )
}
