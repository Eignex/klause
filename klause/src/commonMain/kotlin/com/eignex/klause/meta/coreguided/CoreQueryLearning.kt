package com.eignex.klause.meta.coreguided

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.RetainedBooleanClause
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.saturatedAdd

// One OLL worker owns an append-only factor and Boolean coordinate space. A different
// worker or reconstructed source has no authority to install these clauses.
internal class CoreQueryLearning(private val limit: Int) {
    var clauses: List<RetainedBooleanClause> = emptyList()
        private set
    private var adopted = 0L
    private var peakLiteralBytes = 0L

    private class ClauseKey(val literals: IntArray) {
        private val hash = literals.contentHashCode()
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean =
            other is ClauseKey && literals.contentEquals(other.literals)
    }

    fun complete(session: PropagationSession, cancellation: ExecutionControl, charge: (Long) -> Unit) {
        val learned = session.retainCompletedBooleanClauses(limit, 8 * limit, cancellation)
        if (learned.isEmpty()) return

        val previous = HashSet<ClauseKey>(clauses.size * 2 + 1)
        for (clause in clauses) previous.add(ClauseKey(clause.literals))
        val seen = HashSet<ClauseKey>(limit * 2 + 1)
        val next = ArrayList<RetainedBooleanClause>(minOf(limit, learned.size + clauses.size))
        var added = 0L
        for (clause in learned) {
            charge(1L + clause.literals.size)
            if (next.size == limit) break
            val key = ClauseKey(clause.literals)
            if (seen.add(key)) {
                next.add(clause)
                if (key !in previous) added++
            }
        }
        for (clause in clauses) {
            charge(1L)
            if (next.size == limit) break
            if (seen.add(ClauseKey(clause.literals))) next.add(clause)
        }
        adopted = saturatedAdd(adopted, added)
        clauses = next
        peakLiteralBytes = maxOf(peakLiteralBytes, clauses.sumOf { it.literals.size.toLong() * Int.SIZE_BYTES })
    }

    fun retireCore(literals: IntArray, charge: (Long) -> Unit) {
        if (literals.size > 4 || clauses.isEmpty()) return
        val core = literals.sortedArray()
        charge(core.size.toLong())
        clauses = clauses.filterNot {
            charge(1L + minOf(it.literals.size, core.size))
            it.matches(core)
        }
    }

    fun statistics(): Map<String, Long> = mapOf(
        "coreQueryLearningRetained" to adopted,
        "coreQueryLearningPeakLiteralBytes" to peakLiteralBytes,
    )

    fun close(charge: (Long) -> Unit) {
        charge(clauses.size.toLong())
        clauses = emptyList()
    }
}
