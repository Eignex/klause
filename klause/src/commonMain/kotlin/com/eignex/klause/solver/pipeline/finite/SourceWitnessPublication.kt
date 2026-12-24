package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.coroutines.cancellation.CancellationException

@OptIn(ExperimentalAtomicApi::class)
internal class SourceWitnessPublication(
    private val source: SourceAttachment,
    private val cancellation: ExecutionControl,
) {
    private val failure = AtomicReference<TerminationReason?>(null)
    private val accepted = AtomicReference(false)
    val failed: Boolean get() = failure.load() != null
    val stop: ExecutionControl = ExecutionControl { failed }
    val reason: TerminationReason get() = failure.load() ?: TerminationReason.RepresentationDeclined

    fun accept(sample: Sample): Boolean = accept(OpenTheoryAssignment.Sampled(sample))

    fun accept(assignment: OpenTheoryAssignment, workerStop: ExecutionControl = ExecutionControl.Never): Boolean {
        if (failed) return false
        val stop = cancellation.includingStop(workerStop)
        for (validator in source.witnessValidators) {
            var interrupted = false
            val checked = if (stop()) {
                interrupted = true
                SourceEvidenceCheck.Unavailable("original-source witness checking interrupted")
            } else try {
                validator.validate(assignment, stop).let {
                    if (stop()) {
                        interrupted = true
                        SourceEvidenceCheck.Unavailable("original-source witness checking interrupted")
                    } else it
                }
            } catch (_: CancellationException) {
                interrupted = true
                SourceEvidenceCheck.Unavailable("original-source witness checking interrupted")
            }
            if (checked != SourceEvidenceCheck.Checked) {
                val reason = if (interrupted) {
                    if (stop.deadline()?.hasPassedNow() == true) TerminationReason.Timeout
                    else TerminationReason.Cancelled
                } else TerminationReason.RepresentationDeclined
                failure.compareAndSet(null, reason)
                return false
            }
        }
        if (failed) return false
        accepted.store(true)
        return true
    }

    fun qualify(result: FiniteSolveResult): FiniteSolveResult {
        val completed = result.outcome as? FiniteSolveOutcome.Completed
        completed?.bestSample?.let(::accept)
        val requiresWitness = completed?.verdict in setOf(
            FiniteSolveVerdict.SAT, FiniteSolveVerdict.OPTIMAL, FiniteSolveVerdict.UNBOUNDED,
        )
        if (requiresWitness &&
            !accepted.load()
        ) failure.compareAndSet(null, TerminationReason.RepresentationDeclined)
        if (!failed) return result
        return FiniteSolveResult(result.preparation, result.preparationElapsed, FiniteSolveOutcome.Completed(
            FiniteSolveVerdict.UNKNOWN, completed?.stats ?: SolveStats.EMPTY, 0L, null, completed?.elapsedMs ?: 0L,
        ).withTerminationReason(reason)).also { it.bindCompleteSearchAdmission(result.completeSearchAdmitted) }
    }
}
