package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

// Largest number of attached constraints first (MiniZinc `occurrence`).
@InternalKlauseApi
object Occurrence : VariableSelector {
    override fun fresh() = this

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        session.highestOpenVariable(
            boolScore = { session.boolOccurrenceCount(it).toLong() },
            intScore = { session.intOccurrenceCount(it).toLong() },
        )
}
