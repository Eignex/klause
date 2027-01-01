@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.incumbent

import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

/** Best minimisation score, or positive infinity until the first installation. */
fun IncumbentSource<*, Double>.bound(): Double = current()?.objective ?: Double.POSITIVE_INFINITY

/** What one [IncumbentExchange.offer] did with the candidate it was handed. */
sealed interface Publication<out A, out V> {
    /** Only the publisher that installed this version of the [incumbent] receives this outcome. */
    data class Installed<out A, out V>(val incumbent: VerifiedIncumbent<A, V>) : Publication<A, V>

    /** Verified, but not strictly better than the incumbent standing at the moment of the attempt. */
    data object NotImproving : Publication<Nothing, Nothing>

    /** The verifier refuted the candidate; [reason] is its explanation. Says nothing about the model. */
    data class Rejected(val reason: String) : Publication<Nothing, Nothing>

    /** The verifier could not decide ([reason] says why); the incumbent is untouched. */
    data class Indeterminate(val reason: String) : Publication<Nothing, Nothing>
}

/**
 * Shares the best verified candidate for one run. A single compare-and-set publishes the assignment,
 * objective and version together so readers always see a consistent incumbent.
 */
class IncumbentExchange<A, V>(
    // `improves(candidate, standing)` must be irreflexive and transitive, or versions stop meaning "better".
    private val improves: (V, V) -> Boolean,
    private val verifier: CandidateVerifier<A, V> = CandidateVerifier.trusting(),
) : IncumbentSource<A, V> {

    private val cell = AtomicReference<VerifiedIncumbent<A, V>?>(null)

    override fun current(): VerifiedIncumbent<A, V>? = cell.load()

    /** Verify [assignment]/[objective] and install it when it strictly improves the standing incumbent. */
    fun offer(assignment: A, objective: V): Publication<A, V> {
        val accepted = when (val verdict = verifier.verify(Candidate(assignment, objective))) {
            is Verification.Accepted -> verdict.candidate
            is Verification.Rejected -> return Publication.Rejected(verdict.reason)
            is Verification.Indeterminate -> return Publication.Indeterminate(verdict.reason)
        }
        while (true) {
            val standing = cell.load()
            if (standing != null && !improves(accepted.objective, standing.objective)) return Publication.NotImproving
            val next = VerifiedIncumbent(accepted.assignment, accepted.objective, (standing?.version ?: 0L) + 1L)
            if (cell.compareAndSet(standing, next)) return Publication.Installed(next)
        }
    }

    /** A fresh single-consumer view of this exchange; see [IncumbentSubscription]. */
    fun subscribe(): IncumbentSubscription<A, V> = IncumbentSubscription(this)

    /** The stock exchanges. */
    companion object {
        /** Minimise finite scores. An installed NaN would prevent all subsequent improvements. */
        fun <A> minimizing(): IncumbentExchange<A, Double> = IncumbentExchange(
            improves = { candidate, standing -> candidate < standing },
            verifier = { candidate ->
                if (candidate.objective.isFinite()) {
                    Verification.Accepted(candidate)
                } else {
                    Verification.Rejected("non-finite objective ${candidate.objective}")
                }
            },
        )
    }
}

/** One polling loop's view of an [IncumbentSource]. Each consumer needs its own subscription. */
class IncumbentSubscription<out A, out V>(private val source: IncumbentSource<A, V>) {
    private var seen = 0L

    /** The incumbent if it has advanced since the last poll, else null. */
    fun poll(): VerifiedIncumbent<A, V>? {
        val standing = source.current() ?: return null
        if (standing.version <= seen) return null
        seen = standing.version
        return standing
    }
}
