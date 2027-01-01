package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

@InternalKlauseApi
object IndomainCompactDiffnEnds : ValueSelector {
    override fun fresh() = this

    override fun values(session: PropagationSession, varRef: VarRef, rng: Random): Sequence<Long> {
        val ordinary = IndomainRandom.values(session, varRef, rng)
        if (varRef !is VarRef.IntVar ||
            !session.projection.hasPositiveLinkedDiffnEnd(session.explanationState, varRef.varId)
        ) return ordinary
        // Keep the random draw while giving shorter positive rectangles a balanced first split.
        return sequence {
            val cursor = ordinary.iterator()
            if (!cursor.hasNext()) return@sequence
            val first = cursor.next()
            val domain = session.intDomain(varRef.varId)
            val split = minOf(first, boundsMidpoint(domain))
            val preferred = if (split in domain) split else domain.lower(split)
            yield(preferred)
            if (first != preferred) yield(first)
            for (value in cursor) if (value != preferred) yield(value)
        }
    }
}
