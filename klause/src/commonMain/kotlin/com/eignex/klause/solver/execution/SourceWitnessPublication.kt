package com.eignex.klause.solver.execution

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

    // Finite callbacks arrive one at a time: a portfolio reports under the lock that installs its incumbent, every
    // other engine from the thread that runs it. qualify reads both once the workers have joined.
    private var published: Sample? = null
    private var publications = 0L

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

    // Streams a finite run's accepted points and keeps the last, which stands whatever ends the run.
    fun callbacks(original: FiniteSolveCallbacks): FiniteSolveCallbacks = FiniteSolveCallbacks(
        { sample -> if (publishes(sample)) original.onSample(sample) },
        { improvement -> if (publishes(improvement.sample)) original.onImprovement(improvement) },
    )

    private fun publishes(sample: Sample): Boolean = accept(sample).also {
        if (it) {
            published = sample
            publications++
        }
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
        val kept = published
        val verdict = when {
            kept == null -> FiniteSolveVerdict.UNKNOWN
            // An enumeration has no best sample, and its satisfiable verdict would claim that it found every point.
            completed?.verdict == FiniteSolveVerdict.SAT && completed.bestSample != null -> FiniteSolveVerdict.SAT
            else -> FiniteSolveVerdict.BEST_FOUND
        }
        return FiniteSolveResult(result.preparation, result.preparationElapsed, FiniteSolveOutcome.Completed(
            verdict, completed?.stats ?: SolveStats.EMPTY, publications, kept, completed?.elapsedMs ?: 0L,
        ).withTerminationReason(reason)).also { it.bindCompleteSearchAdmission(result.completeSearchAdmitted) }
    }
}
