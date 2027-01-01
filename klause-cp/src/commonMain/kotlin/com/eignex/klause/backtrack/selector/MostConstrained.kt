package com.eignex.klause.backtrack.selector

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

// Smallest remaining domain, breaking ties by largest number of attached constraints (MiniZinc `most_constrained`).
@InternalKlauseApi
object MostConstrained : VariableSelector {
    override fun fresh() = this

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        session.mostConstrainedOpenVariable()
}
