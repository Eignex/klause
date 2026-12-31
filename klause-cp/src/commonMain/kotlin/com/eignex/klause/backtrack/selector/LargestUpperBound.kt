package com.eignex.klause.backtrack.selector

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random

/** Largest upper bound first (MiniZinc's `largest`). Free bools count as maximum 1. */
object LargestUpperBound : VariableSelector {
    override fun fresh() = this

    override fun pick(session: PropagationSession, rng: Random): VarRef? =
        session.highestOpenVariable(boolScore = { 1L }) { session.intDomain(it).max }
}
